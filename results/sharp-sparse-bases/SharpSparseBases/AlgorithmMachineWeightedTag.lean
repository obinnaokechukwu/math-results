module
public import SharpSparseBases.AlgorithmMachineTinyMono
public import SharpSparseBases.AlgorithmWeightedTerms

/-! A literal finite membership tag is expanded into the exact source
three or nine monomials. All exponent and weight bits are emitted from
actual preserved width templates; there is no supplied coefficient list. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTag
open Turing ConditionalTM2 CountedStackCompiler StackLinker
open SharpSparseBases.Algorithm
inductive Tag | hit (must hit : Bool) | paired (hx mx hy my : Bool)
deriving DecidableEq, Repr, Fintype
def factor : Tag→Factor
  | .hit must hit => hitFactor must hit
  | .paired hx mx hy my => pairedMarkedFactor hx mx hy my
def mono (t : Tag) (i : Fin 10) : Monomial := (factor t).getD i.val ([],0)
def flags (t : Tag) (i : Fin 10) : List Bool := (mono t i).1.map (fun n=>decide (n=1))
def coeff (t : Tag) (i : Fin 10) : Bool := decide ((mono t i).2=1)
theorem factor_length (t : Tag) : (factor t).length≤9 := by cases t <;> decide +revert
theorem flags_length (t : Tag) (i : Fin 10) : (flags t i).length≤4 := by decide +revert
theorem code_exact (t : Tag) (i : Fin 10) :
    ((flags t i).map Bool.toNat,(coeff t i).toNat)=mono t i := by decide +revert

abbrev Bank:=TinyMono.Bank
abbrev Alphabet:=TinyMono.Alphabet
abbrev Reg:=TinyMono.Reg
inductive Phase | loop (t : Tag) (i : Fin 10) | run (t : Tag) (i : Fin 10) (p : TinyMono.Phase)
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout : Layout Alphabet Alphabet := ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def next (i : Fin 10) : Fin 10 := ⟨(i.val+1)%10,by omega⟩
def pushFlags : List Bool→Stmt→Stmt
  | [],p=>p
  | x::xs,p=>.push .flags (fun _=>x) (pushFlags xs p)

def machine : Phase→Stmt
  | .loop t i=>if i.val<(factor t).length then
      pushFlags (flags t i) (.load (fun _=>none) (.goto fun _=>.run t i (.init (coeff t i))))
    else .halt
  | .run t i p=>relocate layout (Phase.run t i) (fun _=>.loop t (next i)) (TinyMono.machine p)

def cfg (p : Phase) (r : Reg) (f e w out : List Bool) : Cfg:=
  ⟨some p,r,TinyMono.owners f e w [] [] out⟩

theorem push_calls (xs : List Bool) (p : Stmt) : stackCalls (pushFlags xs p)=xs.length+stackCalls p := by
  induction xs with
  | nil=>simp [pushFlags]
  | cons x xs ih=>simp [pushFlags,stackCalls,ih];omega
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | loop t i =>
    simp only [machine];split
    · rw [push_calls];simpa [stackCalls] using flags_length t i
    · decide
  | run t i p=>rw [machine,relocate_calls];have h:=TinyMono.stack_calls p;omega

theorem pushFlags_aux (xs f e w out : List Bool) (r : Reg) (p : Stmt) :
    TM2.stepAux (pushFlags xs p) r (TinyMono.owners f e w [] [] out)=
      TM2.stepAux p r (TinyMono.owners (xs.reverse++f) e w [] [] out) := by
  induction xs generalizing f with
  | nil=>simp [pushFlags]
  | cons x xs ih=>
    simp only [pushFlags,TM2.stepAux]
    have h : Function.update (TinyMono.owners f e w [] [] out) .flags (x::f)=
        TinyMono.owners (x::f) e w [] [] out := by funext k;cases k <;> rfl
    change TM2.stepAux (pushFlags xs p) r (Function.update (TinyMono.owners f e w [] [] out) .flags (x::f))=_
    rw [h,ih];simp [List.reverse_cons,List.append_assoc]

theorem one_monomial (b w : ℕ) (t : Tag) (i : Fin 10) (out : List Bool)
    (hb : 0<b) (hw : 0<w) (hi : i.val<(factor t).length) :
    Ticks (TM2.step machine) (1+TinyMono.monoPrice b w (flags t i))
      (cfg (.loop t i) none [] (bits b 0) (bits w 0) out)
      (cfg (.loop t (next i)) none [] (bits b 0) (bits w 0) ((CompactEntry.monomialWire b w (mono t i)).reverse++out)) := by
  have h₁ : TM2.step machine (cfg (.loop t i) none [] (bits b 0) (bits w 0) out)=
      some (cfg (.run t i (.init (coeff t i))) none (flags t i).reverse (bits b 0) (bits w 0) out) := by
    simp only [TM2.step,machine,hi,ite_true,cfg,pushFlags_aux,List.append_nil,TM2.stepAux]
  have h:=TinyMono.encoded_tiny_mono b w (flags t i) (coeff t i) out hb hw
  have hr : Related layout (Phase.run t i) (fun _=>.loop t (next i))
      (TinyMono.prefixInput b w (flags t i) (coeff t i) out)
      (cfg (.run t i (.init (coeff t i))) none (flags t i).reverse (bits b 0) (bits w 0) out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((TinyMono.prefixInput b w (flags t i) (coeff t i) out).stk k).map id=_
    rw [List.map_id]
  obtain ⟨s,ht,hv,_⟩:=halt_to_next layout (Phase.run t i) (fun _=>.loop t (next i))
    TinyMono.machine machine (fun _=>rfl) h hr
  have he : s=(TinyMono.prefixOutput b w (flags t i) (coeff t i) out).stk := by
    funext k;have hh:=congrFun hv k;change (s k).map id=_ at hh;simpa [TinyMono.prefixOutput] using hh
  subst s
  have hf:=ticks_join (ticks_one h₁) ht
  simpa [TinyMono.prefixOutput,cfg,code_exact] using hf


def tagPrice (b w : ℕ) : ℕ:=9*(1+TinyMono.monoPrice b w (List.replicate 4 false))+1
theorem monoPrice_bound (b w : ℕ) (t : Tag) (i : Fin 10) :
    TinyMono.monoPrice b w (flags t i)≤TinyMono.monoPrice b w (List.replicate 4 false) := by
  unfold TinyMono.monoPrice
  rw [List.length_replicate]
  have h:=flags_length t i
  gcongr

theorem loop_from (b w : ℕ) (t : Tag) (n : ℕ) (i : Fin 10)
    (out : List Bool) (hb : 0<b) (hw : 0<w)
    (hi : i.val+n=(factor t).length) :
    ∃ s ≤ n*(1+TinyMono.monoPrice b w (List.replicate 4 false))+1,
      Ticks (TM2.step machine) s
        (cfg (.loop t i) none [] (bits b 0) (bits w 0) out)
        ⟨none,none,TinyMono.owners [] (bits b 0) (bits w 0) [] []
          ((((factor t).drop i.val).flatMap (CompactEntry.monomialWire b w)).reverse++out)⟩ := by
  induction n generalizing i out with
  | zero=>
    have h : ¬ i.val<(factor t).length := by omega
    have hd : (factor t).drop i.val=[] := List.drop_eq_nil_of_le (by omega)
    refine ⟨1,by simp,?_⟩
    apply ticks_one
    simp [TM2.step,machine,h,TM2.stepAux,cfg,hd]
  | succ n ih=>
    have h : i.val<(factor t).length := by omega
    have hh:=factor_length t
    have hn : (next i).val=i.val+1 := by
      unfold next;dsimp;apply Nat.mod_eq_of_lt;omega
    have h₁:=one_monomial b w t i out hb hw h
    obtain ⟨s,hs,h₂⟩:=ih (next i) ((CompactEntry.monomialWire b w (mono t i)).reverse++out) (by omega)
    refine ⟨1+TinyMono.monoPrice b w (flags t i)+s,?_,?_⟩
    · have hbnd:=monoPrice_bound b w t i
      rw [Nat.succ_mul];omega
    · rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.reverse_append]
      have hm : mono t i=(factor t)[i.val] := by
        simp [mono,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
      rw [hn,hm] at h₂
      rw [hm] at h₁
      simpa [List.append_assoc] using ticks_join h₁ h₂

theorem encoded_tag (b w : ℕ) (t : Tag) (out : List Bool) (hb : 0<b) (hw : 0<w) :
    ∃ n≤tagPrice b w, Ticks (TM2.step machine) n
      (cfg (.loop t 0) none [] (bits b 0) (bits w 0) out)
      ⟨none,none,TinyMono.owners [] (bits b 0) (bits w 0) [] []
        (((factor t).flatMap (CompactEntry.monomialWire b w)).reverse++out)⟩ := by
  obtain ⟨n,hn,h⟩:=loop_from b w t (factor t).length 0 out hb hw (by simp)
  refine ⟨n,?_,by simpa using h⟩
  unfold tagPrice
  exact hn.trans (by gcongr;exact factor_length t)

end SharpSparseBases.Algorithm.Binary.WeightedTag
