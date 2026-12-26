module
public import SharpSparseBases.AlgorithmMachineGridScaleOnlineJoin
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridScaleOnlineJoin
open Turing ConditionalTM2 GridJobs GridOnline
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [DecidableEq X] [DecidableEq Y] [∀i,DecidableEq (Z i)]

theorem atom_source (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℕ) (q:Job X Y b a):
    atom (GridAtomScale.sourceMode B q) (rawCoefficient B RT q).positive (num F S base q) (den S q) B RT=
      rawAtom F S base B RT q:=by
  obtain ⟨h₁,h₂⟩:=GridAtomScale.source_coeff q B RT
  simp [atom,rawAtom,h₁,h₂]

theorem encoded_source (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT w:ℕ) (q:Job X Y b a) (s:State) (r:Reg)
    (hn:num F S base q<2^w) (hd:den S q<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hp:(rawAtom F S base B RT q).num<2^w) (hq:(rawAtom F S base B RT q).den<2^w)
    (hterm:s.den*(rawAtom F S base B RT q).num<2^w)
    (hD':(step s (rawAtom F S base B RT q)).den<2^w)
    (hP':(step s (rawAtom F S base B RT q)).pos<2^w)
    (hN':(step s (rawAtom F S base B RT q)).neg<2^w):
    let z:=rawAtom F S base B RT q
    let m:=GridAtomScale.sourceMode B q
    ∃ t≤40*w^2+58*w+37+GridOnlineStep.price w+2*w+4,
      Ticks (TM2.step (machine m z.positive)) t
        (cfg (some (.scale (.copy false .take))) r (GridAtomScale.initial w (num F S base q) (den S q) B RT)
          (GridOnlineStep.inputWords w s z))
        (cfg none none (clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s z))):=by
  dsimp only
  let m:=GridAtomScale.sourceMode B q
  let sign:=(rawCoefficient B RT q).positive
  have e:=atom_source F S base B RT q
  rw [←e] at hp hq hterm hD' hP' hN' ⊢
  exact encoded m sign w (num F S base q) (den S q) B RT s r hn hd hB hRT h1 hD hP hN hp hq hterm hD' hP' hN'
end SharpSparseBases.Algorithm.Binary.GridScaleOnlineJoin
