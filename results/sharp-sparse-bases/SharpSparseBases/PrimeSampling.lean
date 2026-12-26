module
public import SharpSparseBases.PrimeBases
public import SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability
public import Mathlib.Tactic

/-! Finite independent samples for covering a whole dyadic interval.
Deleting distinguished independent slots gives the exact conditional
probability counts used in the small-target construction. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u v w

/-- Projection retaining every draw outside a prescribed set of slots. -/
def retainDraws {I : Type u} {B : Type v} {Λ : Type w} [DecidableEq I]
    (T : Finset I) (ω : (I→B)×Λ) : ({i // i∉T}→B)×Λ :=
  (fun i ↦ ω.1 i.val,ω.2)

theorem uniformProb_retain_le {I : Type u} {B : Type v} {Λ : Type w}
    [Fintype I] [Fintype B] [Fintype Λ] [DecidableEq I] [Nonempty B] [Nonempty Λ]
    (T : Finset I) (P : ((I→B)×Λ)→Prop)
    (hinj : Function.Injective (fun ω : {ω // P ω} ↦ retainDraws T ω.val)) :
    uniformProb P≤1/(Fintype.card B:ℝ)^T.card := by
  classical
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_coe] at hc
  have hcB : 0<(Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  have hcΛ : 0<(Fintype.card Λ:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [uniformProb_eq_card,Fintype.card_prod,Fintype.card_fun]
  push_cast
  calc
    _ ≤ ((Fintype.card B:ℝ)^(Fintype.card I-T.card)*Fintype.card Λ)/
      ((Fintype.card B:ℝ)^Fintype.card I*Fintype.card Λ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by
      have he := Nat.sub_add_cancel (Finset.card_le_univ T)
      nth_rw 2 [← he]
      rw [pow_add]
      field_simp

theorem uniformProb_retain_eq {I : Type u} {B : Type v} {Λ : Type w}
    [Fintype I] [Fintype B] [Fintype Λ] [DecidableEq I] [Nonempty B] [Nonempty Λ]
    (T : Finset I) (P : ((I→B)×Λ)→Prop)
    (hbij : Function.Bijective (fun ω : {ω // P ω} ↦ retainDraws T ω.val)) :
    uniformProb P=1/(Fintype.card B:ℝ)^T.card := by
  classical
  have hc := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_coe] at hc
  have hcB : 0<(Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  have hcΛ : 0<(Fintype.card Λ:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [uniformProb_eq_card,Fintype.card_prod,Fintype.card_fun,hc]
  push_cast
  have he := Nat.sub_add_cancel (Finset.card_le_univ T)
  nth_rw 2 [← he]
  rw [pow_add]
  field_simp

/-- Slot-dependent event, split with the last-column list first. -/
abbrev PrimeSample (P : Finset ℕ) (d s N : ℕ) :=
  (Fin s→Fin N) × ((Fin d×Fin s)→{p // p∈P})

abbrev PrimeSlot (d s : ℕ) := Fin s × (Fin d→Fin s)

/-- Exact prime contribution of a chosen position tuple. -/
def samplePrimeSum {P : Finset ℕ} {d s N : ℕ}
    (ω : PrimeSample P d s N) (u : PrimeSlot d s) : ℕ :=
  ∑ i : Fin d,(ω.2 (i,u.2 i)).val

def sampleSuccess {P : Finset ℕ} {d s N : ℕ}
    (a : ℕ) (u : PrimeSlot d s) (ω : PrimeSample P d s N) : Prop :=
  samplePrimeSum ω u+(ω.1 u.1).val=a

theorem samplePrimeSum_le {P : Finset ℕ} {d s N M : ℕ}
    (hP : ∀ p∈P,p≤M) (ω : PrimeSample P d s N) (u : PrimeSlot d s) :
    samplePrimeSum ω u≤d*M := by
  unfold samplePrimeSum
  calc
    _ ≤ ∑ _i : Fin d,M := Finset.sum_le_sum fun i _ ↦ hP _ (ω.2 (i,u.2 i)).property
    _ = _ := by simp

theorem samplePrimeSum_pos {P : Finset ℕ} {d s N : ℕ} (hd : 0<d)
    (hP : ∀ p∈P,p.Prime) (ω : PrimeSample P d s N) (u : PrimeSlot d s) :
    0<samplePrimeSum ω u := by
  let i : Fin d := ⟨0,hd⟩
  have hpos := (hP _ (ω.2 (i,u.2 i)).property).pos
  exact hpos.trans_le (Finset.single_le_sum (f:=fun j : Fin d ↦ (ω.2 (j,u.2 j)).val)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- A fixed position tuple has exactly probability 1/N of giving the
target, because the unique last column is always in its alphabet. -/
theorem sampleSuccess_prob {P : Finset ℕ} {d s N M a : ℕ}
    (hd : 0<d) (hN : 0<N) (hP : P.Nonempty)
    (hprime : ∀ p∈P,p.Prime) (hM : ∀ p∈P,p≤M)
    (ha : d*M≤a ∧ a≤N) (u : PrimeSlot d s) :
    uniformProb (sampleSuccess (P:=P) (N:=N) a u)=1/(N:ℝ) := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : Nonempty {p // p∈P} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let T : Finset (Fin s) := {u.1}
  have hb : Function.Bijective (fun ω : {ω // sampleSuccess (P:=P) (N:=N) a u ω} ↦ retainDraws T ω.val) := by
    constructor
    · intro ω ω' he
      apply Subtype.ext
      have hp : ω.val.2=ω'.val.2 := by
        have hp' := congrArg Prod.snd he
        exact hp'
      have hL : ω.val.1=ω'.val.1 := by
        funext i
        by_cases hi : i=u.1
        · subst i
          apply Fin.ext
          have hs := ω.property
          have hs' := ω'.property
          unfold sampleSuccess samplePrimeSum at hs hs'
          rw [hp] at hs
          omega
        · have hh := congrArg (fun z : ({i // i∉T}→Fin N)×((Fin d×Fin s)→{p // p∈P}) ↦
            z.1 ⟨i,by simpa [T] using hi⟩) he
          exact hh
      exact Prod.ext hL hp
    · intro z
      let p : ℕ := ∑ i : Fin d,(z.2 (i,u.2 i)).val
      have hp : p≤d*M := by
        dsimp [p]
        calc
          _ ≤ ∑ _i : Fin d,M := Finset.sum_le_sum fun i _ ↦ hM _ (z.2 (i,u.2 i)).property
          _ = _ := by simp
      let i : Fin d := ⟨0,hd⟩
      have hp0 : 0<p := (hprime _ (z.2 (i,u.2 i)).property).pos.trans_le
        (Finset.single_le_sum (f:=fun j : Fin d ↦ (z.2 (j,u.2 j)).val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      let y : Fin N := ⟨a-p,by omega⟩
      let l : Fin s→Fin N := fun j ↦ if hj : j=u.1 then y else z.1 ⟨j,by simpa [T] using hj⟩
      refine ⟨⟨(l,z.2),?_⟩,?_⟩
      · unfold sampleSuccess samplePrimeSum
        change p+(l u.1).val=a
        simp [l,y]
        omega
      · apply Prod.ext
        · funext j
          have hj : j.val≠u.1 := by simpa [T] using j.property
          simp [retainDraws,l,hj]
        · rfl
  have he := uniformProb_retain_eq T _ hb
  simpa [T] using he

/-- Two witnesses using different last slots have joint probability at most
1/N², without requiring their prime slots disjoint. -/
theorem sampleSuccess_pair_diffLast {P : Finset ℕ} {d s N a : ℕ}
    (hN : 0<N) (hP : P.Nonempty) (u v : PrimeSlot d s) (huv : u.1≠v.1) :
    uniformProb (fun ω : PrimeSample P d s N ↦ sampleSuccess a u ω ∧ sampleSuccess a v ω)
      ≤1/(N:ℝ)^2 := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : Nonempty {p // p∈P} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let T : Finset (Fin s) := {u.1,v.1}
  have hinj : Function.Injective (fun ω : {ω : PrimeSample P d s N //
      sampleSuccess a u ω ∧ sampleSuccess a v ω} ↦ retainDraws T ω.val) := by
    intro ω ω' he
    apply Subtype.ext
    have hp : ω.val.2=ω'.val.2 := by
      have hp' := congrArg Prod.snd he
      exact hp'
    have hL : ω.val.1=ω'.val.1 := by
      funext i
      by_cases hi : i=u.1
      · rw [hi]
        apply Fin.ext
        have hs := ω.property.1
        have hs' := ω'.property.1
        unfold sampleSuccess samplePrimeSum at hs hs'
        rw [hp] at hs
        omega
      · by_cases hj : i=v.1
        · rw [hj]
          apply Fin.ext
          have hs := ω.property.2
          have hs' := ω'.property.2
          unfold sampleSuccess samplePrimeSum at hs hs'
          rw [hp] at hs
          omega
        · have hh := congrArg (fun z : ({i // i∉T}→Fin N)×((Fin d×Fin s)→{p // p∈P}) ↦
              z.1 ⟨i,by simp [T,hi,hj]⟩) he
          exact hh
    exact Prod.ext hL hp
  have he := uniformProb_retain_le T _ hinj
  simpa [T,huv] using he


/-- When the last slot is shared but prime slots differ, two independent
prime draws are determined by the common column and all other draws.
This proves an upper bound rather than assuming independence. -/
theorem sampleSuccess_pair_diffPrime {P : Finset ℕ} {d s N a : ℕ}
    (hN : 0<N) (hP : P.Nonempty) (u v : PrimeSlot d s) (i : Fin d)
    (hi : u.2 i≠v.2 i) :
    uniformProb (fun ω : PrimeSample P d s N ↦ sampleSuccess a u ω ∧ sampleSuccess a v ω)
      ≤1/(P.card:ℝ)^2 := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : Nonempty {p // p∈P} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let U := (i,u.2 i)
  let V := (i,v.2 i)
  have hUV : U≠V := by intro h; exact hi (congrArg Prod.snd h)
  let T : Finset (Fin d×Fin s) := {U,V}
  let Q : (((Fin d×Fin s)→{p // p∈P})×(Fin s→Fin N))→Prop :=
    fun ω ↦ sampleSuccess a u ω.swap ∧ sampleSuccess a v ω.swap
  have hinj : Function.Injective (fun ω : {ω // Q ω} ↦ retainDraws T ω.val) := by
    intro ω ω' he
    apply Subtype.ext
    have hlast : ω.val.2=ω'.val.2 := by
      have hp := congrArg Prod.snd he
      exact hp
    have hother (j : Fin d×Fin s) (hj : j∉T) : ω.val.1 j=ω'.val.1 j := by
      exact congrArg (fun z : ({j // j∉T}→{p // p∈P})×(Fin s→Fin N) ↦ z.1 ⟨j,hj⟩) he
    have huv (t : PrimeSlot d s) (ht : sampleSuccess a t ω.val.swap)
        (ht' : sampleSuccess a t ω'.val.swap) :
        ω.val.1 (i,t.2 i)=ω'.val.1 (i,t.2 i) := by
      apply Subtype.ext
      have hsum : ∑ j∈Finset.univ.erase i,(ω.val.1 (j,t.2 j)).val =
          ∑ j∈Finset.univ.erase i,(ω'.val.1 (j,t.2 j)).val := by
        apply Finset.sum_congr rfl
        intro j hj
        have hn : j≠i := Finset.ne_of_mem_erase hj
        have hnot : (j,t.2 j)∉T := by
          simp [T,U,V,Prod.mk.injEq,hn]
        rw [hother _ hnot]
      have hs := Finset.sum_erase_add (f:=fun j : Fin d ↦ (ω.val.1 (j,t.2 j)).val)
        Finset.univ (Finset.mem_univ i)
      have hs' := Finset.sum_erase_add (f:=fun j : Fin d ↦ (ω'.val.1 (j,t.2 j)).val)
        Finset.univ (Finset.mem_univ i)
      unfold sampleSuccess samplePrimeSum at ht ht'
      change (∑ j : Fin d,(ω.val.1 (j,t.2 j)).val)+(ω.val.2 t.1).val=a at ht
      change (∑ j : Fin d,(ω'.val.1 (j,t.2 j)).val)+(ω'.val.2 t.1).val=a at ht'
      rw [hlast] at ht
      omega
    apply Prod.ext _ hlast
    funext j
    by_cases hj : j=U
    · rw [hj]
      exact huv u ω.property.1 ω'.property.1
    · by_cases hv : j=V
      · rw [hv]
        exact huv v ω.property.2 ω'.property.2
      · exact hother j (by simp [T,hj,hv])
  have hb := uniformProb_retain_le T Q hinj
  have hprob : uniformProb (fun ω : PrimeSample P d s N ↦ sampleSuccess a u ω ∧ sampleSuccess a v ω)=
      uniformProb Q := by
    rw [uniformProb_eq_card,uniformProb_eq_card]
    congr 1
    · let E : {ω : PrimeSample P d s N // sampleSuccess a u ω ∧ sampleSuccess a v ω} ≃
          {ω // Q ω} := {
          toFun := fun ω ↦ ⟨ω.val.swap,ω.property⟩
          invFun := fun ω ↦ ⟨ω.val.swap,ω.property⟩
          left_inv := fun ω ↦ by cases ω; rfl
          right_inv := fun ω ↦ by cases ω; rfl }
      exact_mod_cast Fintype.card_congr E
    · rw [Fintype.card_prod,Fintype.card_prod,Nat.mul_comm]
  rw [hprob]
  simpa [T,hUV] using hb


noncomputable def sampleWitnessCount {P : Finset ℕ} {d s N : ℕ}
    (a : ℕ) (ω : PrimeSample P d s N) : ℝ := by
  classical
  exact ∑ u : PrimeSlot d s, if sampleSuccess a u ω then 1 else 0

theorem sampleSlot_card (d s : ℕ) : Fintype.card (PrimeSlot d s)=s^(d+1) := by
  simp [pow_succ,mul_comm]

theorem sampleWitnessCount_mean {P : Finset ℕ} {d s N M a : ℕ}
    (hd : 0<d) (hN : 0<N) (hP : P.Nonempty)
    (hprime : ∀ p∈P,p.Prime) (hM : ∀ p∈P,p≤M)
    (ha : d*M≤a ∧ a≤N) :
    uniformMean (sampleWitnessCount (P:=P) (d:=d) (s:=s) (N:=N) a)
      = (s:ℝ)^(d+1)/N := by
  classical
  unfold sampleWitnessCount
  rw [uniformMean_sum]
  have he (u : PrimeSlot d s) : uniformMean (fun ω : PrimeSample P d s N ↦
      if sampleSuccess a u ω then (1:ℝ) else 0) =1/(N:ℝ) :=
    sampleSuccess_prob hd hN hP hprime hM ha u
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sampleSlot_card,Nat.cast_pow]
  ring

/-- A fixed last slot leaves exactly s^d choices of prime positions. -/
theorem sampleSlot_sameLast_card {d s : ℕ} (u : PrimeSlot d s) :
    ((Finset.univ : Finset (PrimeSlot d s)).filter fun v ↦ v.1=u.1).card=s^d := by
  classical
  have he : (Finset.univ : Finset (PrimeSlot d s)).filter (fun v ↦ v.1=u.1)=
      (Finset.univ : Finset (Fin d→Fin s)).image (fun t ↦ (u.1,t)) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      exact ⟨v.2,Prod.ext h.symm rfl⟩
    · rintro ⟨t,ht⟩
      exact (congrArg Prod.fst ht).symm
  rw [he,Finset.card_image_of_injective]
  · simp
  · intro x y h; exact congrArg Prod.snd h

/-- A literal second moment upper bound. Pairs with different final
positions pay N^{-2}; only the s^{2d+1} pairs sharing a last position
can require the weaker inverse prime-alphabet squared charge. -/
theorem sampleWitnessCount_second {P : Finset ℕ} {d s N M a : ℕ}
    (hd : 0<d) (hN : 0<N) (hP : P.Nonempty)
    (hprime : ∀ p∈P,p.Prime) (hM : ∀ p∈P,p≤M)
    (ha : d*M≤a ∧ a≤N) :
    uniformMean (fun ω : PrimeSample P d s N ↦ (sampleWitnessCount a ω)^2) ≤
      (s:ℝ)^(d+1)/N + ((s:ℝ)^(d+1)/N)^2 +
      (s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2 := by
  classical
  let I := PrimeSlot d s
  have hEq : uniformMean (fun ω : PrimeSample P d s N ↦ (sampleWitnessCount a ω)^2) =
      ∑ u : I,∑ v : I,uniformProb (fun ω : PrimeSample P d s N ↦
        sampleSuccess a u ω ∧ sampleSuccess a v ω) := by
    have hprod (ω : PrimeSample P d s N) :
        (sampleWitnessCount a ω)^2 = ∑ u : I,∑ v : I,
        (if sampleSuccess a u ω ∧ sampleSuccess a v ω then (1:ℝ) else 0) := by
      rw [sampleWitnessCount,pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hu : sampleSuccess a u ω <;> by_cases hv : sampleSuccess a v ω <;> simp [hu,hv]
    simp_rw [hprod,uniformMean_sum]
    unfold uniformProb
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    funext ω
    by_cases hh : sampleSuccess a u ω ∧ sampleSuccess a v ω <;> simp [hh]
  have hpoint (u v : I) : uniformProb (fun ω : PrimeSample P d s N ↦
      sampleSuccess a u ω ∧ sampleSuccess a v ω) ≤
      (if u=v then 1/(N:ℝ) else 0)+(1/(N:ℝ)^2)+
        (if u.1=v.1 then 1/(P.card:ℝ)^2 else 0) := by
    by_cases huv : u=v
    · subst v
      simp only [and_self,ite_true]
      rw [sampleSuccess_prob hd hN hP hprime hM ha]
      linarith [show 0≤1/(N:ℝ)^2 by positivity,show 0≤1/(P.card:ℝ)^2 by positivity]
    · by_cases hl : u.1=v.1
      · have hdiff : u.2≠v.2 := fun h ↦ huv (Prod.ext hl h)
        obtain ⟨i,hi⟩ : ∃ i,u.2 i≠v.2 i := by
          by_contra! h
          exact hdiff (funext h)
        have hh := sampleSuccess_pair_diffPrime (a:=a) hN hP u v i hi
        simp [huv,hl]
        exact hh.trans (by simp only [one_div]; exact le_add_of_nonneg_left (by positivity))
      · have hh := sampleSuccess_pair_diffLast (a:=a) hN hP u v hl
        simpa [huv,hl] using hh
  rw [hEq]
  calc
    _ ≤ ∑ u : I,∑ v : I,
        ((if u=v then 1/(N:ℝ) else 0)+(1/(N:ℝ)^2)+
          (if u.1=v.1 then 1/(P.card:ℝ)^2 else 0)) := Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun v _ ↦ hpoint u v
    _ = _ := by
      have he (u : I) : ∑ v : I, (if u.1=v.1 then 1/(P.card:ℝ)^2 else 0) =
          (s:ℝ)^d/(P.card:ℝ)^2 := by
        rw [← Finset.sum_filter]
        have hS : (Finset.univ : Finset I).filter (fun v ↦ u.1=v.1)=
          (Finset.univ : Finset I).filter (fun v ↦ v.1=u.1) := by
          ext v; simp [eq_comm]
        rw [hS,Finset.sum_const,sampleSlot_sameLast_card]
        simp; ring
      simp only [Finset.sum_add_distrib,he]
      simp [I,Finset.sum_ite_eq,Finset.sum_const,nsmul_eq_mul]
      ring


/-- Finite Paley–Zygmund in the form needed here, obtained by Cauchy–Schwarz
on the literal finite sample. -/
theorem uniformProb_nonzero_bound {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (E : Ω→Prop) (f : Ω→ℝ) (μ C : ℝ) (hμ : 0≤μ) (hC : 0<C)
    (hm : μ≤uniformMean f) (hs : uniformMean (fun ω ↦ (f ω)^2)≤C)
    (hz : ∀ ω, ¬E ω → f ω=0) :
    μ^2/C≤uniformProb E := by
  classical
  let g : Ω→ℝ := fun ω ↦ if E ω then 1 else 0
  have hfg (ω : Ω) : g ω*f ω=f ω := by by_cases h : E ω <;> simp [g,h,hz ω]
  have hg (ω : Ω) : (g ω)^2=g ω := by by_cases h : E ω <;> simp [g,h]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) g f
  simp only [hfg,hg] at hh
  have hN : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : μ*(Fintype.card Ω:ℝ)≤∑ ω,f ω := (le_div_iff₀ hN).mp hm
  have hS : ∑ ω,(f ω)^2≤C*(Fintype.card Ω:ℝ) := (div_le_iff₀ hN).mp hs
  have hg0 : 0≤∑ ω,g ω := Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; split <;> positivity
  have hs0 : 0≤∑ ω,(f ω)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod := (pow_le_pow_left₀ (mul_nonneg hμ hN.le) hM 2).trans
    (hh.trans (mul_le_mul_of_nonneg_left hS hg0))
  unfold uniformProb uniformMean
  change μ^2/C≤(∑ ω,g ω)/(Fintype.card Ω:ℝ)
  apply (div_le_div_iff₀ hC hN).mpr
  have ht : (μ^2*(Fintype.card Ω:ℝ))*(Fintype.card Ω:ℝ) ≤
        ((∑ ω,g ω)*C)*(Fintype.card Ω:ℝ) := by nlinarith only [hprod]
  exact le_of_mul_le_mul_right ht hN

/-- The moment estimate gives a uniform positive hit probability whenever
the explicit numerical moment ratio is bounded. -/
theorem sampleHit_lower {P : Finset ℕ} {d s N M a : ℕ}
    (hd : 0<d) (hs : 0<s) (hN : 0<N) (hP : P.Nonempty)
    (hprime : ∀ p∈P,p.Prime) (hM : ∀ p∈P,p≤M)
    (ha : d*M≤a ∧ a≤N) {η : ℝ} (_hη : 0<η)
    (hnum : η*((s:ℝ)^(d+1)/N + ((s:ℝ)^(d+1)/N)^2+
      (s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2)≤((s:ℝ)^(d+1)/N)^2) :
    η≤uniformProb (fun ω : PrimeSample P d s N ↦ ∃ u,sampleSuccess a u ω) := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : Nonempty {p // p∈P} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  have hs0 : 0<(s:ℝ) := by exact_mod_cast hs
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hη' : 0<((s:ℝ)^(d+1)/N + ((s:ℝ)^(d+1)/N)^2+
      (s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2) := by positivity
  have h := uniformProb_nonzero_bound (fun ω : PrimeSample P d s N ↦ ∃ u,sampleSuccess a u ω)
    (sampleWitnessCount a) ((s:ℝ)^(d+1)/N)
    ((s:ℝ)^(d+1)/N + ((s:ℝ)^(d+1)/N)^2+(s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2)
    (by positivity) hη'
    (sampleWitnessCount_mean hd hN hP hprime hM ha).symm.le
    (sampleWitnessCount_second hd hN hP hprime hM ha) (by
      intro ω hw
      unfold sampleWitnessCount
      apply Finset.sum_eq_zero
      intro u _
      exact ite_eq_right (fun hu ↦ hw ⟨u,hu⟩))
  exact ((le_div_iff₀ hη').mpr hnum).trans h

/-- Deciders do not affect actual uniform event probability. -/
theorem uniformProb_indicator {Ω : Type u} [Fintype Ω] (E : Ω→Prop) [DecidablePred E] :
    uniformProb E=uniformMean (fun ω ↦ if E ω then (1:ℝ) else 0) := by
  unfold uniformProb
  congr 1
  funext ω
  by_cases h : E ω <;> simp [h]

/-- Exact mass of the complement event. -/
theorem uniformProb_not {Ω : Type u} [Fintype Ω] [Nonempty Ω] (E : Ω→Prop) :
    uniformProb (fun ω ↦ ¬E ω)=1-uniformProb E := by
  classical
  rw [uniformProb_indicator,uniformProb_indicator]
  unfold uniformMean
  have he (ω : Ω) : (if ¬E ω then (1:ℝ) else 0)=1-(if E ω then 1 else 0) := by
    by_cases h : E ω <;> simp [h]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hN : (Fintype.card Ω:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem uniformProb_range {Ω : Type u} [Fintype Ω] [Nonempty Ω] (E : Ω→Prop) :
    0≤uniformProb E ∧ uniformProb E≤1 := by
  classical
  unfold uniformProb
  have h0 := uniformMean_mono (f:=fun _ : Ω ↦ (0:ℝ))
    (g:=fun ω ↦ if E ω then 1 else 0) (fun ω ↦ by split <;> norm_num)
  have h1 := uniformMean_mono (f:=fun ω : Ω ↦ if E ω then (1:ℝ) else 0)
    (g:=fun _ ↦ 1) (fun ω ↦ by split <;> norm_num)
  simpa only [uniformMean_const] using And.intro h0 h1

/-- All independent repetitions miss a fixed event with the exact
product probability; no repeated draws are treated as distinct values. -/
theorem uniformProb_all_miss {Ω : Type u} [Fintype Ω] [Nonempty Ω] (E : Ω→Prop) (l : ℕ) :
    uniformProb (fun ω : Fin l→Ω ↦ ∀ i,¬E (ω i))=(1-uniformProb E)^l := by
  classical
  let F := {ω : Ω // ¬E ω}
  let G := {ω : Fin l→Ω // ∀ i,¬E (ω i)}
  let e : G ≃ (Fin l→F) := {
    toFun := fun ω i ↦ ⟨ω.val i,ω.property i⟩
    invFun := fun ω ↦ ⟨fun i ↦ (ω i).val, fun i ↦ (ω i).property⟩
    left_inv := by intro ω; rfl
    right_inv := by intro ω; rfl }
  rw [← uniformProb_not,uniformProb_eq_card,uniformProb_eq_card]
  change (Fintype.card G:ℝ)/Fintype.card (Fin l→Ω) =
    ((Fintype.card F:ℝ)/Fintype.card Ω)^l
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rw [div_pow]

/-- Finite union bound plus independent repetitions. -/
theorem exists_repetitions_cover {Ω : Type u} {A : Type v} [Fintype Ω] [Nonempty Ω]
    [Fintype A] (E : A→Ω→Prop) {l : ℕ} {η : ℝ} (_hη : 0<η) (_hη1 : η≤1)
    (hhit : ∀ a,η≤uniformProb (E a))
    (hl : (Fintype.card A:ℝ)*(1-η)^l<1) :
    ∃ ω : Fin l→Ω,∀ a,∃ i,E a (ω i) := by
  classical
  have hpoint (ω : Fin l→Ω) :
      (if ∃ a,∀ i,¬E a (ω i) then (1:ℝ) else 0) ≤
        ∑ a : A, if ∀ i,¬E a (ω i) then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨a,ha⟩ := h
      have hh := Finset.single_le_sum (f:=fun a : A ↦ if ∀ i,¬E a (ω i) then (1:ℝ) else 0)
        (fun _ _ ↦ by split <;> positivity) (Finset.mem_univ a)
      simpa [ha] using hh
    · exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
  have hu : uniformProb (fun ω : Fin l→Ω ↦ ∃ a,∀ i,¬E a (ω i)) ≤
      (Fintype.card A:ℝ)*(1-η)^l := by
    rw [uniformProb_indicator]
    apply (uniformMean_mono hpoint).trans
    rw [uniformMean_sum]
    calc
      _ = ∑ a : A,uniformProb (fun ω : Fin l→Ω ↦ ∀ i,¬E a (ω i)) := by simp only [uniformProb_indicator]
      _ ≤ ∑ _a : A,(1-η)^l := by
        apply Finset.sum_le_sum
        intro a _
        rw [uniformProb_all_miss]
        apply pow_le_pow_left₀ (sub_nonneg.mpr (uniformProb_range (E a)).2)
        linarith [hhit a]
      _ = _ := by simp [nsmul_eq_mul]
  by_contra! hn
  have hall (ω : Fin l→Ω) : ∃ a,∀ i,¬E a (ω i) := hn ω
  rw [uniformProb_indicator] at hu
  simpa [hall,uniformMean_const] using hu.trans_lt hl


/-- Actual union of finitely many successful sample lists. The probability
bounds are justified by the preceding moment proof and repetition lemma. -/
theorem sampled_prime_box {P A : Finset ℕ} {d s N M l : ℕ}
    (hd : 0<d) (hs : 0<s) (hN : 0<N) (hP : P.Nonempty)
    (hprime : ∀ p∈P,p.Prime) (hM : ∀ p∈P,p≤M)
    (ha : ∀ a∈A,d*M≤a ∧ a≤N)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1)
    (hnum : η*((s:ℝ)^(d+1)/N+((s:ℝ)^(d+1)/N)^2+
      (s:ℝ)^(d+1)*s^d/(P.card:ℝ)^2)≤((s:ℝ)^(d+1)/N)^2)
    (hl : (A.card:ℝ)*(1-η)^l<1) :
    ∃ P' D : Finset ℕ, P'⊆P ∧ PrimeShiftCovers d (↑A) (↑P') (↑D) ∧
      P'.card+D.card≤(d+1)*s*l := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : Nonempty {p // p∈P} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let E : {a // a∈A}→PrimeSample P d s N→Prop :=
    fun a ω ↦ ∃ u,sampleSuccess a.val u ω
  have hhit : ∀ a,η≤uniformProb (E a) := fun a ↦
    sampleHit_lower hd hs hN hP hprime hM (ha a.val a.property) hη hnum
  obtain ⟨ω,hω⟩ := exists_repetitions_cover E hη hη1 hhit (by simpa using hl)
  let P' : Finset ℕ := Finset.univ.image
    (fun p : Fin l×(Fin d×Fin s) ↦ ((ω p.1).2 p.2).val)
  let D : Finset ℕ := Finset.univ.image
    (fun p : Fin l×Fin s ↦ ((ω p.1).1 p.2).val)
  have hsub : P'⊆P := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ((ω i.1).2 i.2).property
  have hPcard : P'.card≤l*(d*s) := by
    exact Finset.card_image_le.trans (by simp)
  have hDcard : D.card≤l*s := by exact Finset.card_image_le.trans (by simp)
  refine ⟨P',D,hsub,?_,?_⟩
  · intro a ha
    obtain ⟨j,u,hu⟩ := hω ⟨a,ha⟩
    refine ⟨fun i ↦ ((ω j).2 (i,u.2 i)).val,?_,((ω j).1 u.1).val,?_,?_⟩
    · intro i
      exact Finset.mem_image.mpr ⟨(j,i,u.2 i),Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,u.1),Finset.mem_univ _,rfl⟩
    · exact hu
  · exact (Nat.add_le_add hPcard hDcard).trans_eq (by ring)

end SharpSparseBases
