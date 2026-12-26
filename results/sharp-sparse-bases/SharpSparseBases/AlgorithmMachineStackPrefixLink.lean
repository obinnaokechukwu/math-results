module
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.StackLinker
open Turing ConditionalTM2
variable {K J Λ Δ σ:Type} [DecidableEq K] [DecidableEq J]
variable {Γ:K→Type} {Ω:J→Type}

theorem ticks_none_terminal (M:Λ→TM2.Stmt Γ Λ σ) {n:ℕ} {a z:TM2.Cfg Γ Λ σ}
    (h:Ticks (TM2.step M) n a z) (ha:a.l=none):z.l=none:=by
  rcases a with ⟨l,v,s⟩
  change l=none at ha
  subst l
  cases h with
  | nil=>rfl
  | cons hstep _=>cases hstep

/-- A prefix that ends in an active child state may be lifted into a
    wrapper whose terminal child labels have a different continuation.
    No child halt can occur on such a prefix. -/
theorem relocate_active_prefix (e:Layout Γ Ω) (tag:Λ→Δ) (finish:σ→Δ)
    (child:Λ→TM2.Stmt Γ Λ σ) (parent:Δ→TM2.Stmt Ω Δ σ)
    (terminal:Λ→Prop) (hhalt:∀q,terminal q→child q=.halt)
    (hcode:∀q,¬terminal q→parent (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a z:TM2.Cfg Γ Λ σ} (h:Ticks (TM2.step child) n a z)
    (hz:z.l.isSome=true) {b:TM2.Cfg Ω Δ σ} (hb:Related e tag finish a b):
    ∃ d,Ticks (TM2.step parent) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k,j≠e.slot k)→d.stk j=b.stk j):=by
  induction h generalizing b with
  | nil _=>exact ⟨b,.nil b,hb,fun _ _=>rfl⟩
  | @cons n a u z h hu ih=>
    rcases a with ⟨p,v,r⟩
    cases p with
    | none=>cases h
    | some q=>
      have hq:¬terminal q:=by
        intro hterm
        have H:TM2.stepAux (child q) v r=u:=Option.some.inj h
        rw [hhalt q hterm] at H
        have hn:u.l=none:=by rw [←H];rfl
        rw [ticks_none_terminal child hu hn] at hz
        contradiction
      rcases b with ⟨p',v',s⟩
      obtain ⟨hp,hv,hs⟩:=hb
      change p'=some (tag q) at hp
      change v'=v at hv
      change project e s=r at hs
      subst p';subst v';subst r
      let mid:=TM2.stepAux (relocate e tag finish (child q)) v s
      have hM:TM2.step parent ⟨some (tag q),v,s⟩=some mid:=by rw [TM2.step,hcode q hq]
      have hx:TM2.stepAux (child q) v (project e s)=u:=Option.some.inj h
      have H:=relocate_step e tag finish (child q) s v
      rw [hx] at H
      obtain ⟨d,hD,hr,hf⟩:=ih hz ⟨H.1,H.2.1,H.2.2⟩
      exact ⟨d,.cons hM hD,hr,fun j hj=>(hf j hj).trans (relocate_frame e tag finish (child q) s v j hj)⟩

end SharpSparseBases.Algorithm.Binary.StackLinker
