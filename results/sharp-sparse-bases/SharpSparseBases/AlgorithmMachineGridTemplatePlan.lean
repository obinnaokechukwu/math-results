module
public import SharpSparseBases.AlgorithmMachineGridFanoutTail
public import SharpSparseBases.AlgorithmMachineGridFinalProjection
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridTemplatePlan
open Turing ConditionalTM2 CountedStackCompiler
inductive Source (H:ℕ) | size (i:Fin H) | len (i:Fin H) | targets | quota | nc
deriving DecidableEq,Fintype
inductive Dest (H:ℕ) | siteHi (i:Fin H) | template (j:Fin 4) | permRad (j:Fin 3) | permHi (j:Fin 3)
deriving DecidableEq,Fintype
abbrev S H:=Fintype.card (Source H)
abbrev D H:=Fintype.card (Dest H)
noncomputable def srcEquiv (H:ℕ):Source H≃Fin (S H):=Fintype.equivFin _
noncomputable def destEquiv (H:ℕ):Dest H≃Fin (D H):=Fintype.equivFin _
def row {H:ℕ} (hH:0<H):Fin H:=⟨0,hH⟩
def col {H:ℕ} (hH:0<H):Fin H:=⟨H-1,by omega⟩
def routeSource {H:ℕ} (hH:0<H):Dest H→Source H
 | .siteHi j=>.len j.rev
 | .template j=>![.size (col hH),.quota,.targets,.nc] j
 | .permRad j=>![.size (row hH),.size (col hH),.targets] j
 | .permHi j=>![.size (col hH),.targets,.size (row hH)] j
def trimDest {H:ℕ}:Dest H→Bool | .siteHi _ | .permHi _=>true | _=>false
noncomputable def route {H:ℕ} (hH:0<H):Fin (D H)→Fin (S H):=fun j=>srcEquiv H (routeSource hH ((destEquiv H).symm j))
noncomputable def trim {H:ℕ}:Fin (D H)→Bool:=fun j=>trimDest ((destEquiv H).symm j)
def tokens (n:ℕ):List Bool:=List.replicate n false
def sourceVal {H:ℕ} (sizes lens:Fin H→ℕ) (C T NC:ℕ):Source H→ℕ
 | .size i=>sizes i | .len i=>lens i | .targets=>C | .quota=>T | .nc=>NC
noncomputable def sourceWords {H:ℕ} (sizes lens:Fin H→ℕ) (C T NC:ℕ):Fin (S H)→List Bool:=
  fun j=>tokens (sourceVal sizes lens C T NC ((srcEquiv H).symm j))
def destVal {H:ℕ} (hH:0<H) (sizes lens:Fin H→ℕ) (C T NC:ℕ) (j:Dest H):ℕ:=
  sourceVal sizes lens C T NC (routeSource hH j)-(if trimDest j then 1 else 0)
theorem d_pos (H:ℕ):0<D H:=Fintype.card_pos_iff.mpr ⟨Dest.template 0⟩
theorem tail_tokens (b:Bool) (n:ℕ):GridFanoutTail.trimmed b (tokens n)=tokens (n-(if b then 1 else 0)):=by cases b <;> cases n <;> rfl
theorem encoded {H:ℕ} (hH:0<H) (sizes lens:Fin H→ℕ) (C T NC:ℕ) (v:Option Bool):
    let src:=sourceWords sizes lens C T NC
    Ticks (TM2.step (GridFanoutTail.machine (route hH) trim))
      (LocalRouteCopy.priceFrom (route hH) ⟨0,d_pos H⟩ src+D H+1)
      (GridFanoutTail.cfg (some (.copy (.copy ⟨0,d_pos H⟩ .take))) v src (fun _=>[]))
      (GridFanoutTail.cfg none none src (fun j=>tokens (destVal hH sizes lens C T NC ((destEquiv H).symm j)))):=by
  intro src
  have h:=GridFanoutTail.encoded (d_pos H) (route hH) trim src v
  have he:(fun j=>GridFanoutTail.trimmed (trim j) (src (route hH j)))=
      (fun j=>tokens (destVal hH sizes lens C T NC ((destEquiv H).symm j))):=by
    funext j
    simp [trim,src,sourceWords,route,destVal,tail_tokens]
  rwa [he] at h
def destSlot {H:ℕ}:Dest H→GridFinalProjection.Bank H
 | .siteHi j=>.grid (.site (.hi j))
 | .template j=>.grid (.projection (.stage (.template j)))
 | .permRad j=>.perm (.read (.addr (.radix j)))
 | .permHi j=>.perm (.hi j)
theorem destSlot_inj {H:ℕ}:Function.Injective (destSlot (H:=H)):=by
  intro a b h;cases a <;> cases b <;> simp_all [destSlot]
end SharpSparseBases.Algorithm.Binary.GridTemplatePlan
