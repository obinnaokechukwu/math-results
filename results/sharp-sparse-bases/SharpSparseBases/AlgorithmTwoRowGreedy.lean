module
public import SharpSparseBases.AlgorithmTwoSourceSelect
public import SharpSparseBases.AlgorithmRows
import all SharpSparseBases.UnweightedWitness
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! # Actual deterministic row scan after a successful h=2 sample. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r b k : ℕ} {Z : Fin 0→Type}

def twoRowCover (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (w : Fin b→Fin N) (x : Fin R) : Finset (Fin r) :=
  Finset.univ.filter (fun a=>(List.ofFn w).contains (T.F x a emptyMiddle))

theorem twoRowCover_eq (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (w : Fin b→Fin N) (x : Fin R) :
    twoRowCover T w x=sampleRowCover T x (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)) := by
  classical
  ext a
  simp only [twoRowCover,sampleRowCover,Finset.mem_filter,Finset.mem_univ,true_and,List.contains_iff_mem,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨emptyMiddle,fun j=>Fin.elim0 j,Fin.castAdd 0 i,?_⟩
    change Fin.addCases (motive:=fun _=>Fin N) w (fun i : Fin 0=>Fin.elim0 i) (Fin.castAdd 0 i)=T.F x a emptyMiddle
    rw [Fin.addCases_left]
    exact hi
  · rintro ⟨z,_,i,hi⟩
    have he : z=emptyMiddle := by funext j; exact Fin.elim0 j
    rw [he] at hi
    refine Fin.addCases (fun j=>?_) (fun j=>Fin.elim0 j) i hi
    intro h
    change Fin.addCases (motive:=fun _=>Fin N) w (fun i : Fin 0=>Fin.elim0 i) (Fin.castAdd 0 j)=T.F x a emptyMiddle at h
    rw [Fin.addCases_left] at h
    exact ⟨j,h⟩

theorem twoRowScan_markedMass (T : SolvedTable (Fin R) (Fin r) Z (Fin N))
    (w : Fin b→Fin N) (δ : ℚ) (hδ : δ<1) (hk : 0<k) :
    let rows := selectRows (twoRowCover T w) ((1-δ)*k)
    let U := coveredRows (twoRowCover T w) rows
    let s := completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)
    (δ:ℝ)*(∑ a : Fin r,totalMarkedCount (k:=k) T a s) ≤ ∑ a∈U,totalMarkedCount (k:=k) T a s := by
  dsimp
  classical
  let s := completeTwoSample (Z:=Z) w (fun i : Fin 0=>Fin.elim0 i)
  let U:=coveredRows (twoRowCover T w) (selectRows (twoRowCover T w) ((1-δ)*k))
  have ht : 0<(1-δ)*(k:ℚ) := by positivity
  have hstop := (selectRows_correct (twoRowCover T w) _ ht).2
  have h := greedy_marked_mass (twoRowCover T w)
    (fun v : Fin R × UnweightedWitness (Fin r) 0 b k=>v.1) (fun v=>v.2.1.val)
    (allSuccessfulWitnesses (k:=k) T s) U k δ
    (fun v _=>v.2.1.property)
    (fun v hv=>by
      rw [twoRowCover_eq]
      exact witnessTarget_subset_sampleRowCover T v.1 v.2 s (Finset.mem_filter.mp hv).2)
    (fun x=>by
      have hh := hstop x
      change ((twoRowCover T w x \ U).card:ℚ)<(1-δ)*k at hh
      exact_mod_cast hh)
  simpa only [←totalMarkedCount_eq_markedWitnessCount] using h

theorem twoRowScan_coverage (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (w : Fin b→Fin N)
    (δ : ℚ) (hδ0 : 0<δ) (hδ1 : δ<1) (hk : 0<k) (C : ℝ) (hC : 0<C)
    (hJ : 0<(∑ a : Fin r,totalMarkedCount (k:=k) T a (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i))))
    (hK : (∑ a : Fin r,(totalMarkedCount (k:=k) T a (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)))^2)*
      r ≤ C*(∑ a : Fin r,totalMarkedCount (k:=k) T a (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)))^2) :
    let rows := selectRows (twoRowCover T w) ((1-δ)*k)
    let U := coveredRows (twoRowCover T w) rows
    (δ:ℝ)^2*r/C≤U.card ∧ (rows.card:ℝ)*((1-(δ:ℝ))*k)≤U.card := by
  dsimp
  classical
  let s := completeTwoSample (Z:=Z) w (fun i : Fin 0=>Fin.elim0 i)
  let rows:=selectRows (twoRowCover T w) ((1-δ)*k)
  let U:=coveredRows (twoRowCover T w) rows
  let J:=∑ a : Fin r,totalMarkedCount (k:=k) T a s
  let K:=∑ a : Fin r,(totalMarkedCount (k:=k) T a s)^2
  have hmass := twoRowScan_markedMass T w δ hδ1 hk
  change (δ:ℝ)*J≤∑ a∈U,totalMarkedCount (k:=k) T a s at hmass
  have hcs := marked_mass_cauchy (fun _ : Unit=>U) (fun _ a=>totalMarkedCount (k:=k) T a s)
  simp only [Finset.univ_unique,Finset.sum_singleton] at hcs
  change (∑ a∈U,totalMarkedCount (k:=k) T a s)^2≤(U.card:ℝ)*K at hcs
  change 0<J at hJ
  change K*(r:ℝ)≤C*J^2 at hK
  have hδ : 0<(δ:ℝ) := by exact_mod_cast hδ0
  have hmass' : ((δ:ℝ)*J)^2≤(∑ a∈U,totalMarkedCount (k:=k) T a s)^2 :=
    sq_le_sq' (by have hp := mul_pos hδ hJ; linarith) hmass
  have hA := hmass'.trans hcs
  have hr : 0≤(r:ℝ) := by positivity
  have hU : 0≤(U.card:ℝ) := by positivity
  refine ⟨(div_le_iff₀ hC).2 ?_,?_⟩
  · have hB := (mul_le_mul_of_nonneg_right hA hr).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hK hU)
    have hJ2 : 0<J^2 := by positivity
    apply le_of_mul_le_mul_right _ hJ2
    nlinarith
  · have ht : 0<(1-δ)*(k:ℚ) := by positivity
    have hc := (selectRows_correct (twoRowCover T w) _ ht).1
    exact_mod_cast hc

end SharpSparseBases.Algorithm
