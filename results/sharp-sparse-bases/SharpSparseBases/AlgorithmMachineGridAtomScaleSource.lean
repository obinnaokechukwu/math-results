module
public import SharpSparseBases.AlgorithmMachineGridAtomScale
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineRaw
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridAtomScale
open GridJobs GridOnline Turing ConditionalTM2
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {X Y:Type u} [DecidableEq X]

def sourceMode (B:ℕ):Job X Y b a→Mode
  | .inl _=>.unit
  | .inr (.inl _)=>.unit
  | .inr (.inr q)=>if q.1=q.2.1 ∨ B=0 then .vanish else .cross

theorem source_coeff (q:Job X Y b a) (B RT:ℕ):
    coeff (sourceMode B q) B RT false=(rawCoefficient B RT q).num ∧
    coeff (sourceMode B q) B RT true=(rawCoefficient B RT q).den:=by
  cases q with
  | inl q=>exact ⟨rfl,rfl⟩
  | inr q=>cases q with
    | inl q=>exact ⟨rfl,rfl⟩
    | inr q=>by_cases h:q.1=q.2.1 ∨ B=0 <;> simp [sourceMode,rawCoefficient,h,coeff]

variable {Z:Fin d→Type u} [DecidableEq Y] [∀i,DecidableEq (Z i)]
theorem encoded_source_scale (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (q:Job X Y b a) (B RT w:ℕ) (r:Reg)
    (hn:num F S base q<2^w) (hd:den S q<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hp:(rawAtom F S base B RT q).num<2^w) (hq:(rawAtom F S base B RT q).den<2^w):
    let m:=sourceMode B q
    ∃ t≤40*w^2+58*w+37,∃ v,Ticks (TM2.step (machine m)) t
      (cfg (some (.copy false .take)) r (initial w (num F S base q) (den S q) B RT))
      (cfg none v (fun k=>match k with
        | .numOut=>bits w (rawAtom F S base B RT q).num
        | .denOut=>bits w (rawAtom F S base B RT q).den
        | .RT=>bits w RT | .B=>bits w B | .zero=>bits w 0 | .one=>bits w 1 | _=>[])):=by
  dsimp only
  obtain ⟨hc₁,hc₂⟩:=source_coeff q B RT
  have hp':num F S base q*coeff (sourceMode B q) B RT false<2^w:=by
    rw [hc₁];exact hp
  have hq':den S q*coeff (sourceMode B q) B RT true<2^w:=by
    rw [hc₂];exact hq
  obtain ⟨t,ht,v,hh⟩:=encoded (sourceMode B q) w (num F S base q) (den S q) B RT r hn hd hB hRT h1 hp' hq'
  have he:output (sourceMode B q) w (num F S base q) (den S q) B RT=
      (fun k=>match k with
        | .numOut=>bits w (rawAtom F S base B RT q).num
        | .denOut=>bits w (rawAtom F S base B RT q).den
        | .RT=>bits w RT | .B=>bits w B | .zero=>bits w 0 | .one=>bits w 1 | _=>[]):=by
    funext k;cases k <;> simp [output,rawAtom,hc₁,hc₂]
  rw [he] at hh
  exact ⟨t,ht,v,hh⟩

end SharpSparseBases.Algorithm.Binary.GridAtomScale
