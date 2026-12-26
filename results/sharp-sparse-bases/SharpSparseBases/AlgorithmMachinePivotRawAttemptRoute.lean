module
public import SharpSparseBases.AlgorithmMachinePivotAtomicCore
public import SharpSparseBases.AlgorithmMachinePivotDensePrepared
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawAttemptRoute
open SharpSparseBases.Algorithm
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Raw (K:ℕ) | empty | axis (i:Fin K) | cap (i:Fin K) | rank (i:Fin K) | level | quota | count |
 unit | zero | oneRev | weight | weights | incidence | residual | sentinel | tail
deriving DecidableEq,Repr,Fintype
def rawWords {K:ℕ} (rad digits:Fin K→ℕ) (v s C w W:ℕ)
 (weights incidence residual tail:List Bool):Raw K→List Bool
 | .empty=>[] | .axis i=>List.replicate (rad i) true | .cap i=>List.replicate (rad i-1) false
 | .rank i=>List.replicate (digits i) false | .level=>List.replicate v false
 | .quota=>List.replicate s true | .count=>List.replicate C true
 | .unit=>bits w 1 | .zero=>bits w 0 | .oneRev=>(bits w 1).reverse | .weight=>bits w W
 | .weights=>weights | .incidence=>incidence | .residual=>residual | .sentinel=>[false] | .tail=>tail
def tokenRoute {d:ℕ} (i:Fin (d+4)):Raw (d+2):=
 if h:i.val<d+2 then .axis ⟨i.val,h⟩ else if i=PivotAtomicCore.levelIndex d then .level else .count
def middleAxis {d:ℕ} (i:Fin d):Fin (d+2):=i.castSucc.succ
def lastAxis (d:ℕ):Fin (d+2):=Fin.last (d+1)
def initRoute {d:ℕ}:PivotAtomicCore.Bank d→Raw (d+2)
 | .tokens (.field i .input)=>tokenRoute i
 | .eligible .rank=>.rank 0 | .eligible .cap=>.cap 0
 | .middle (.rank i)=>.rank (middleAxis i)
 | .middle (.cap i)=>.cap (middleAxis i)
 | .quota (.convert false .count)=>.quota
 | .quota (.convert _ .word)=>.zero
 | .cls (.cls (.axis i))=>.axis i.rev
 | .cls (.cls (.radix i))=>.cap i.rev
 | .cls (.cls .unit)=>.unit
 | .cls (.cls (.static .incidence))=>.incidence
 | .cls (.cls (.static .residual))=>.residual
 | .cls (.cls (.static .zeroNum))=>.zero
 | .cls (.cls (.static .zeroCount))=>.zero
 | _=>.empty
def finalRoute {d:ℕ}:PivotDenseFrame.Source (d+2)→Sum (Raw (d+2)) (PivotAtomicCore.Bank d)
 | .empty=>.inl .empty
 | .radix i=>.inr (.tokens (.field (PivotAtomicCore.axisIndex i) .mask))
 | .digit i=>if i=0 then .inl .empty else .inl (.rank i)
 | .pivot=>.inl (.rank 0)
 | .rowsTrue=>.inl (.axis 0)
 | .rowsFalse=>.inr (.tokens (.field (PivotAtomicCore.axisIndex 0) .mask))
 | .lastTrue=>.inl (.axis (lastAxis d))
 | .lastFalse=>.inr (.tokens (.field (PivotAtomicCore.axisIndex (lastAxis d)) .mask))
 | .lastTail=>.inr (.tokens (.field (PivotAtomicCore.axisIndex (lastAxis d)) .radix))
 | .countTrue=>.inl .count
 | .countFalse=>.inr (.tokens (.field (PivotAtomicCore.countIndex d) .mask))
 | .eligible=>.inr (.eligible .out)
 | .mid=>.inr (.middle .out)
 | .data=>.inr (.cls (PivotRawClass.denseKey (d+2)))
 | .inc=>.inr (.cls .restricted)
 | .sentinel=>.inl .sentinel
 | .zero=>.inl .zero
 | .one=>.inl .oneRev
 | .quota=>.inl .quota
 | .quotaWord=>.inr (.quota (.convert false .word))
 | .quotaMinus=>.inr (.quota (.convert true .word))
 | .weight=>.inl .weight
 | .weights=>.inl .weights
 | .tail=>.inl .tail
def tokenSrc {d:ℕ} (raw:Raw (d+2)→List Bool):Fin (d+4)→List Bool:=fun i=>raw (tokenRoute i)
theorem axis_token {d:ℕ} (i:Fin (d+2)):tokenRoute (PivotAtomicCore.axisIndex i)=.axis i:=by
 simp [tokenRoute,PivotAtomicCore.axisIndex,i.isLt]
theorem count_token (d:ℕ):tokenRoute (PivotAtomicCore.countIndex d)=.count:=by
 simp [tokenRoute,PivotAtomicCore.countIndex,PivotAtomicCore.levelIndex]
theorem level_token (d:ℕ):tokenRoute (PivotAtomicCore.levelIndex d)=.level:=by simp [tokenRoute,PivotAtomicCore.levelIndex]
theorem axis_pol {d:ℕ} (i:Fin (d+2)):PivotAtomicCore.pol d (PivotAtomicCore.axisIndex i)=false:=by
 simp [PivotAtomicCore.pol,PivotAtomicCore.axisIndex,PivotAtomicCore.levelIndex,Fin.ext_iff,show i.val≠d+3 by have :=i.isLt;omega]
theorem count_pol (d:ℕ):PivotAtomicCore.pol d (PivotAtomicCore.countIndex d)=false:=by
 simp [PivotAtomicCore.pol,PivotAtomicCore.countIndex,PivotAtomicCore.levelIndex]
set_option linter.unusedSimpArgs false in
theorem init_exact {d:ℕ} (rad digits:Fin (d+2)→ℕ) (v s C w W:ℕ)
 (weights tail:List Bool) (req:List Recount.Request) (res:List Bool)
 (hfit:∀i,digits i<rad i):
 let raw:=rawWords rad digits v s C w W weights (Recount.recountWire req) res tail
 let lo:=fun i=>digits (middleAxis i)
 let hi:=fun i=>rad (middleAxis i)-digits (middleAxis i)-1
 ∀j,raw (initRoute j)=PivotAtomicCore.init (tokenSrc raw) (digits 0) (rad 0) s w v lo hi (fun i=>rad i.rev) req res j:=by
 intro raw lo hi j
 cases j with
 | tokens j=>rcases j with ⟨i,k⟩;cases k <;> rfl
 | eligible j=>cases j <;> rfl
 | middle j=>cases j with
   | rank i=>rfl
   | cap i=>
     have H:lo i+hi i=rad (middleAxis i)-1:=by dsimp [lo,hi];have :=hfit (middleAxis i);omega
     change List.replicate (rad (middleAxis i)-1) false=List.replicate (lo i+hi i) false
     rw [H]
   | _=>rfl
 | quota j=>cases j with
   | convert b k=>cases b <;> cases k <;> rfl
   | _=>rfl
 | cls j=>cases j with
   | cls j=>cases j with
     | static k=>cases k <;> rfl
     | child k=>simp [raw,rawWords,initRoute,PivotAtomicCore.init,PivotAtomicCore.owners,PivotRawClass.owners,ClassRawQuery.owners]
     | _=>rfl
   | _=>rfl


theorem final_exact {d:ℕ} (rad digits:Fin (d+2)→ℕ) (v s C w W:ℕ)
 (weights tail:List Bool) (req:List Recount.Request) (res:List Bool)
 (a:PivotAtomicCore.Store d)
 (hMask:∀i,a (.tokens (.field i .mask))=List.replicate ((tokenSrc (rawWords rad digits v s C w W weights (Recount.recountWire req) res tail) i).length) (PivotAtomicCore.pol d i))
 (hTail:∀i,a (.tokens (.field i .radix))=List.replicate ((tokenSrc (rawWords rad digits v s C w W weights (Recount.recountWire req) res tail) i).length-1) false)
 (hElig:a (.eligible .out)=PivotRankMask.word true (digits 0) (rad 0-digits 0-1))
 (hMid:a (.middle .out)=(List.ofFn fun i=>PivotRankMask.word false (digits (middleAxis i)) (rad (middleAxis i)-digits (middleAxis i)-1)).flatten)
 (hQuota:a (.quota (.convert false .word))=bits w s) (hMinus:a (.quota (.convert true .word))=bits w (s-1))
 (hData:a (.cls (PivotRawClass.denseKey (d+2)))=ClassDense.denseTable (fun i=>rad i.rev) res req v)
 (hInc:a (.cls .restricted)=Recount.recountWire (PivotRestrictRequests.restrict req res)):
 let raw:=rawWords rad digits v s C w W weights (Recount.recountWire req) res tail
 let src:=PivotDenseFrame.sourceWords rad (fun i=>if i=0 then 0 else digits i) (digits 0) (rad 0) (rad (lastAxis d)) C w s W
   (PivotRankMask.word true (digits 0) (rad 0-digits 0-1))
   (List.ofFn fun i=>PivotRankMask.word false (digits (middleAxis i)) (rad (middleAxis i)-digits (middleAxis i)-1)).flatten
   (ClassDense.denseTable (fun i=>rad i.rev) res req v) (Recount.recountWire (PivotRestrictRequests.restrict req res)) weights tail
 ∀j,Sum.elim raw a (finalRoute j)=src j:=by
 intro raw src j
 have hRad (i:Fin (d+2)):a (.tokens (.field (PivotAtomicCore.axisIndex i) .mask))=List.replicate (rad i) false:=by
   rw [hMask]
   simp [tokenSrc,axis_token,axis_pol,rawWords]
 have hCap (i:Fin (d+2)):a (.tokens (.field (PivotAtomicCore.axisIndex i) .radix))=List.replicate (rad i-1) false:=by
   rw [hTail];simp [tokenSrc,axis_token,rawWords]
 have hC:a (.tokens (.field (PivotAtomicCore.countIndex d) .mask))=List.replicate C false:=by
   rw [hMask];simp [tokenSrc,count_token,count_pol,rawWords]
 cases j with
 | radix i=>exact hRad i
 | digit i=>by_cases h:i=0 <;> simp [finalRoute,raw,rawWords,src,PivotDenseFrame.sourceWords,LocalAddressChain.tokens,LocalUnaryAddress.tokens,h]
 | rowsFalse=>exact hRad 0
 | lastFalse=>exact hRad (lastAxis d)
 | lastTail=>exact hCap (lastAxis d)
 | countFalse=>exact hC
 | eligible=>exact hElig
 | mid=>exact hMid
 | data=>exact hData
 | inc=>exact hInc
 | quotaWord=>exact hQuota
 | quotaMinus=>exact hMinus
 | _=>rfl
end SharpSparseBases.Algorithm.Binary.PivotRawAttemptRoute
