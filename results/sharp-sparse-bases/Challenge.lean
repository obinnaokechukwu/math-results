module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open scoped BigOperators Pointwise
namespace SharpSparseBases
universe u v
variable {h d : ℕ}
abbrev Tuple (α : Fin h → Type u) := ∀ i, α i
abbrev Box (α : Fin h → Type u) := ∀ i, Finset (α i)
def boxTuples {α : Fin h → Type u} (B : Box α) : Finset (Tuple α) :=
  Fintype.piFinset B
def outputs {α : Fin h → Type u} {A : Type v} [DecidableEq A] (T : Tuple α → A) (B : Box α) : Finset A := (boxTuples B).image T
def Covers {α : Fin h → Type u} {A : Type v} [DecidableEq A] (T : Tuple α → A) (B : Box α) (S : Finset A) : Prop := S ⊆ outputs T B
def weightedCost {α : Fin h → Type u} (w : Fin h → ℝ) (B : Box α) : ℝ :=
  ∑ i, w i*(B i).card
def unitCost {α : Fin h → Type u} (B : Box α) : ℕ := ∑ i,(B i).card
def commonBox {A : Type u} (B : Finset A) : Box (fun _ : Fin h ↦ A) := fun _ ↦ B
structure LatinTable (α : Fin h → Type u) (A : Type u) where
  map : Tuple α → A
  coordinate_bijective : ∀ (i : Fin h) (t : Tuple α),
    Function.Bijective (fun x : α i ↦ map (Function.update t i x))
structure SolvedTable (X A : Type u) (Z : Fin d → Type u) (Last : Type u) where
  F : X → A → Tuple Z → Last
  injective_row : ∀ a z, Function.Injective (fun x ↦ F x a z)
  injective_target : ∀ x z, Function.Injective (fun a ↦ F x a z)
  injective_middle : ∀ x a z (i : Fin d),
    Function.Injective (fun y : Z i ↦ F x a (Function.update z i y))
namespace LatinTable
variable {α : Fin h→Type u} {A : Type u} (T : LatinTable α A)
end LatinTable
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u v
variable {h : ℕ}
def mSubsets (A : Type u) [Fintype A] (m : ℕ) : Finset (Finset A) :=
  Finset.univ.powersetCard m
noncomputable def uniformProbability (A : Type u) [Fintype A] (m : ℕ) (E : Finset A → Prop) : ℝ := by
  classical
  exact (@Finset.filter (Finset A) E (fun _ ↦ Classical.propDecidable _) (mSubsets A m)).card / ((mSubsets A m).card:ℝ)
noncomputable def smallLists (A : Type u) [Fintype A] (q : ℕ) : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter (fun B ↦ B.card≤q)
theorem weighted_box_probability_bound {α : Fin h→Type u} [∀ i,Fintype (α i)] {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A] (T : Tuple α→A) (N : ℕ) (hA : Fintype.card A=N) (hα : ∀ i,Fintype.card (α i)=N) (w : Fin h→ℝ) (hw : ∀ i,1≤w i) (m q : ℕ) (hm : m≤N) (hq : q≤h*N) : uniformProbability A m (fun S ↦ ∃ B : Box α, weightedCost w B≤q ∧ Covers T B S) ≤ (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/(N*(∏ i,w i)))^m := by sorry
theorem common_list_probability_bound {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A] (T : (Fin h→A)→A) (hh : 1≤h) (N : ℕ) (hA : Fintype.card A=N) (m q : ℕ) (hm : m≤N) (hq : q≤N) : uniformProbability A m (fun S ↦ ∃ B : Finset A,B.card≤q ∧ Covers T (commonBox B) S) ≤ (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/N)^m := by sorry
end SharpSparseBases
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases
noncomputable def lowerJ (h : ℕ) (N m P : ℝ) : ℝ :=
  Real.log (N*(Real.log N)^h*P/m^h)
noncomputable def lowerCoeff (h : ℕ) (ε : ℝ) : ℝ :=
  (1-ε)*h/(h-1:ℕ)
noncomputable def lowerRawBudget (h : ℕ) (ε N m P : ℝ) : ℝ :=
  lowerCoeff h ε*m*lowerJ h N m P/Real.log N
noncomputable def lowerBudget (h : ℕ) (ε N m P : ℝ) : ℕ :=
  ⌊lowerRawBudget h ε N m P⌋₊
structure LowerCountingRange (h : ℕ) (N m P : ℕ→ℝ) : Prop where
  N_atTop : Tendsto N atTop atTop
  m_pos : ∀ᶠ n in atTop,0<m n
  P_pos : ∀ᶠ n in atTop,0<P n
  P_small : Tendsto (fun n ↦ Real.log (P n)/Real.log (N n)) atTop (𝓝 0)
  J_atTop : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)) atTop atTop
  J_small : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)/Real.log (N n)) atTop (𝓝 0)
noncomputable def lowerLogExpression (h : ℕ) (N m P : ℝ) (q : ℕ) : ℝ :=
  Real.log ((q:ℝ)+1)+(q:ℝ)*Real.log (Real.exp 1*h*N/q)+m*Real.log ((q:ℝ)^h/(N*P))
theorem lower_count_log_limit {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1) (N m P : ℕ→ℝ) (H : LowerCountingRange h N m P) : Tendsto (fun n ↦ lowerLogExpression h (N n) (m n) (P n) (lowerBudget h ε (N n) (m n) (P n))/(m n*lowerJ h (N n) (m n) (P n))) atTop (𝓝 (-ε)) := by sorry
theorem weighted_box_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ) (T : ∀ n,(Fin h→Fin (N n))→Fin (N n)) (w : ℕ→Fin h→ℝ) (hw : ∀ᶠ n in atTop,∀ i,1≤w n i) (hm : ∀ᶠ n in atTop,m n≤N n) (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun n ↦ ∏ i,w n i)) : Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n) (fun S ↦ ∃ B : Box (fun _ : Fin h ↦ Fin (N n)), weightedCost (w n) B≤(lowerBudget h ε (N n) (m n) (∏ i,w n i):ℝ) ∧ Covers (T n) B S)) atTop (𝓝 0) := by sorry
theorem common_list_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ) (T : ∀ n,(Fin h→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)) : Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n) (fun S ↦ ∃ B : Finset (Fin (N n)),B.card≤lowerBudget h ε (N n) (m n) 1 ∧ Covers (T n) (commonBox B) S)) atTop (𝓝 0) := by sorry
noncomputable def criticalTargets (h : ℕ) (N : ℝ) : ℕ :=
  ⌊N^((1:ℝ)/h)⌋₊
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
def NatBasisCovers (h : ℕ) (A B : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℕ, (∀ i,t i∈B) ∧ ∑ i,t i=a
def IntBasisCovers (h : ℕ) (A B : Set ℤ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℤ, (∀ i,t i∈B) ∧ ∑ i,t i=a
def PrimeShiftCovers (d : ℕ) (A P D : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin d → ℕ, (∀ i,t i∈P) ∧ ∃ y∈D, (∑ i,t i)+y=a
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
open Filter Real
namespace SharpSparseBases
noncomputable def countUpTo (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun x ↦ x∈S).card
noncomputable def rootScale (h n : ℕ) : ℝ := (n:ℝ)^((h:ℝ)⁻¹)
def CountLittleO (S : Set ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (countUpTo S n:ℝ) ≤ ε*g n
def EnvelopeLittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, f n ≤ ε*g n
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases
noncomputable def primeSparseU (h N m : ℕ) : ℝ :=
  log (rootScale h N*log N/(m:ℝ))
noncomputable def sparseScale (h N m : ℕ) : ℝ :=
  ((h:ℝ)^2/(h-1:ℕ))*(m:ℝ)*primeSparseU h N m/log N
end SharpSparseBases
end
public section
namespace SharpSparseBases
open scoped BigOperators
universe u v w z
noncomputable def uniformMean {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω
def coveredRows {X : Type u} {A : Type v} [DecidableEq A] (cover : X → Finset A) (rows : Finset X) : Finset A := rows.biUnion cover
noncomputable def markedWitnessCount {W : Type u} {A : Type v} [DecidableEq A] (success : Finset W) (target : W → Finset A) (a : A) : ℝ :=
  ((success.filter fun w => a ∈ target w).card : ℝ)
theorem greedy_selection {Ω : Type u} {X : Type v} {A : Type w} {W : Type z} [Fintype Ω] [Nonempty Ω] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] (cover : Ω → X → Finset A) (row : W → X) (target : W → Finset A) (success : Ω → Finset W) (k : ℕ) (hk : 0 < k) (δ C μ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C) (hμ : 0 < μ) (hr : 0 < Fintype.card A) (hcard : ∀ ω w, w ∈ success ω → (target w).card = k) (hsub : ∀ ω w, w ∈ success ω → target w ⊆ cover ω (row w)) (hmean : ∀ a, uniformMean (fun ω => markedWitnessCount (success ω) target a) = μ) (hmoment : ∀ a, uniformMean (fun ω => (markedWitnessCount (success ω) target a)^2) ≤ C*μ^2) : ∃ (ω : Ω) (rows : Finset X), δ^2 * Fintype.card A / C ≤ ((coveredRows (cover ω) rows).card : ℝ) ∧ (rows.card : ℝ) * ((1-δ)*k) ≤ (coveredRows (cover ω) rows).card := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u v w
noncomputable def uniformProb {Ω : Type u} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  by classical exact uniformMean (fun ω => if P ω then 1 else 0)
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
def SolvedBoxUpper (e : ℕ) : Prop :=
  ∀ (N : ℕ→ℕ) (X A : ℕ→Type) (Z : ℕ→Fin e→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (A n)] [∀ n i,Fintype (Z n i)],
    ∀ (T : ∀ n,SolvedTable (X n) (A n) (Z n) (Fin (N n))),
    Tendsto (fun n ↦ (N n:ℝ)) atTop atTop →
    (∀ᶠ n in atTop,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n) →
    Tendsto (fun n ↦ log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) →
    (∀ i,Tendsto (fun n ↦ log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) →
    (∀ᶠ n in atTop,0<Fintype.card (A n)) →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))) atTop atTop →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))/log (N n:ℝ)) atTop (𝓝 0) →
    ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧
        (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (e+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (e+2) (N n) (Fintype.card (A n))
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped BigOperators
universe u
noncomputable def sparseU (h : ℕ) (N m : ℝ) : ℝ :=
  log (N^((h:ℝ)⁻¹)*log N/m)
noncomputable def sparseValue (h : ℕ) (N m : ℝ) : ℝ :=
  (h:ℝ)^2/(h-1:ℕ)*m*sparseU h N m/log N
def otherCost {h : ℕ} {α : Fin h→Type u} (row : Fin h) (B : Box α) : ℕ :=
  ∑ i∈Finset.univ.erase row, (B i).card
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {h : ℕ} {T : Type u} [DecidableEq T] {P : Fin h→Type u} [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)]
def deleteCoordinate {α : Fin h→Type u} (i : Fin h) (x : ∀ j,α j) : ∀ j : {j : Fin h // j≠i}, α j.val := fun j=>x j.val
def LinePacking (π : ∀ i,T→P i) (M : Finset T) : Prop :=
  ∀ i,Set.InjOn (π i) (M : Set T)
def MaximalLinePacking (π : ∀ i,T→P i) (E M : Finset T) : Prop :=
  M⊆E ∧ LinePacking π M ∧ ∀ x∈E,LinePacking π (insert x M) → x∈M
def RequestMass (E : Finset T) (μ : T→ℝ) : Prop :=
  (∀ x,0≤μ x) ∧ ∑ x∈E,μ x=1
def collisionProbability (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ) (i : Fin h) : ℝ :=
  ∑ x∈E,∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y
theorem maximalLinePacking_thinning (π : ∀ i,T→P i) (E M : Finset T) (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h) (hM : MaximalLinePacking π E M) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ) (hcoll : ∀ i,collisionProbability π E μ i≤Δ/V) : V/((h:ℝ)^2*Δ)≤(M.card:ℝ) := by sorry
noncomputable def linePackingNumber (π : ∀ i,T→P i) (E : Finset T) : ℕ := by
  classical
  exact ((E.powerset.filter (LinePacking π)).image Finset.card).sup id
theorem linePackingNumber_spread_bound (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ) (hc : ∀ i,collisionProbability π E μ i≤Δ/V) : V/((h:ℝ)^2*Δ)≤(linePackingNumber π E:ℝ) := by sorry
omit [∀ i,Fintype (P i)] in
theorem linePackingNumber_uniform_spread (π : ∀ i,T→P i) (E : Finset T) (hE : E.Nonempty) (hh : 0<h) : ∃ μ : T→ℝ,RequestMass E μ ∧ ∀ i,collisionProbability π E μ i=1/(linePackingNumber π E:ℝ) := by sorry
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u v
section Multiplicity
variable {C Cell : Type u} [Fintype C] [DecidableEq Cell]
def MarkedCells (E : C→Finset Cell) : Finset Cell := Finset.univ.biUnion E
end Multiplicity
section Grid
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
abbrev GridTuple (Z : Fin d→Type u) := ∀ i,Z i
abbrev GridCell (X Y : Type u) (Z : Fin d→Type u) := X × GridTuple Z × Y
abbrev GridIndex (b : Fin d→ℕ) := ∀ i,Fin (b i)
abbrev GridDraw (Z : Fin d→Type u) (b : Fin d→ℕ) := ∀ i,Fin (b i)→Z i
structure PartialGridLatin (E : C→Finset (GridCell X Y Z)) : Prop where
  last_unique : ∀ c x z y y', (x,z,y)∈E c → (x,z,y')∈E c → y=y'
  row_unique : ∀ c x x' z y, (x,z,y)∈E c → (x',z,y)∈E c → x=x'
  middle_unique : ∀ c x y z z' (i : Fin d), (x,z,y)∈E c → (x,z',y)∈E c →
    (∀ j, j≠i → z j=z' j) → z i=z' i
def gridValue {b : Fin d→ℕ} (g : GridDraw Z b) (u : GridIndex b) : GridTuple Z :=
  fun i=>g i (u i)
def rawRowSites {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) (x : X) : Finset (GridIndex b × Y) :=
  Finset.univ.filter (fun p=>(x,gridValue g p.1,p.2)∈F)
structure RetainedGrid {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) where
  sites : X→Finset (GridIndex b × Y)
  sub_raw : ∀ x,sites x⊆rawRowSites F g x
  unique_column : ∀ x,Set.InjOn Prod.snd (sites x : Set (GridIndex b × Y))
def GridRowColumns {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b} (G : RetainedGrid F g) (x : X) : Finset Y := (G.sites x).image Prod.snd
end Grid
section Trim
variable {I : Type u} {Y : Type v} [DecidableEq I] [DecidableEq Y]
end Trim
section Retention
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
end Retention
section UniformGrid
variable {d : ℕ} {Z : Fin d→Type u} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}
end UniformGrid
section CollisionMoments
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u} [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}
end CollisionMoments
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
abbrev GridAxisValue (X Y : Type u) (Z : Fin d→Type u) := X ⊕ (Y ⊕ (Σ i,Z i))
def gridCellTuple (p : GridCell X Y Z) : Fin (d+2)→GridAxisValue X Y Z :=
  Fin.cases (.inl p.1) (Fin.lastCases (.inr (.inl p.2.2)) (fun i=>.inr (.inr ⟨i,p.2.1 i⟩)))
def gridDelete (i : Fin (d+2)) (p : GridCell X Y Z) :=
  deleteCoordinate i (gridCellTuple p)
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y : Type u} {Z : Fin d→Type u} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}
section Within
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {C : Type u} [Fintype C]
abbrev CrossIndex (b : Fin d→ℕ) (Y : Type u) := GridIndex b×GridIndex b×Y
end Within
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
section General
variable {A : Type u} [Fintype A] [DecidableEq A]
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
end General
section Grid
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u} [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C] [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
noncomputable def retainedCross {F : Finset (GridCell X Y Z)} {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset (CrossIndex b Y) :=
  Finset.univ.filter (fun p=>(p.1,p.2.2)∈G.sites x ∧
    (p.2.1,p.2.2)∈G.sites x' ∧ p.1 i≠p.2.1 i)
noncomputable def gridBadColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset Y :=
  (retainedCross G x x' i).image (fun p=>p.2.2)
end Grid
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}
noncomputable def overlapG [Fintype (Tuple Z)] (T : SolvedTable X A Z Last) (x y : X) (a c : A) : ℝ :=
  uniformProb fun z => T.F x a z = T.F y c z
noncomputable def overlapTotal [Fintype A] [Fintype (Tuple Z)] (T : SolvedTable X A Z Last) (x y : X) : ℝ := ∑ a, ∑ c, overlapG T x y a c
def rowOutputs [Fintype A] [DecidableEq Last] (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z) : Finset Last := Finset.univ.image (fun a => T.F x a z)
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}
variable [Fintype A] [DecidableEq Last]
noncomputable def pivotIncidences (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z) (rows : Finset X) (a : A) : Finset {l // l ∈ rowOutputs T x z} :=
  by classical exact Finset.univ.filter (fun l => ∃ y∈rows, T.F y a z = l.val)
noncomputable def pivotCovered (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z) (rows : Finset X) (columns : Finset {l // l ∈ rowOutputs T x z}) : Finset A :=
  by classical exact Finset.univ.filter fun a => (pivotIncidences T x z rows a ∩ columns).Nonempty
theorem commonRow_pivot [Nonempty A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [DecidableEq X] (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X) (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y) {s : ℕ} (hs : 0<s) (hs' : (s:ℝ) ≤ (neighbors.card:ℝ)*H/(2*Fintype.card A)) : ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}), rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧ ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤ (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by sorry
theorem commonRow_pivot_no_intermediate [Nonempty A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [Subsingleton (Tuple Z)] [DecidableEq X] (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X) (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y) {s : ℕ} (hs : 0<s) (hs' : s ≤ neighbors.card) : ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}), rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧ ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤ (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by sorry
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u} [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C] [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}
noncomputable def gridMisalignedColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) : Finset Y :=
  Finset.univ.biUnion (fun i : Fin d=>gridBadColumns G x x' i)
def gridCommonTupleColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (k : GridIndex b) : Finset Y :=
  Finset.univ.filter (fun y=>(k,y)∈G.sites x ∧ (k,y)∈G.sites x')
section Trimmed
variable [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
end Trimmed
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
section GridScale
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}
theorem grid_trimmed_from_power_envelopes {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (K Q G : ℝ) (hK : (32*(8*(d+2)):ℝ)+8≤K)
    (hRN : (Fintype.card X:ℝ)≤K^(100*(d+2))) (hR : 0<Fintype.card X)
    (hTlo : K^(100*(d+2)-101)≤(Fintype.card C:ℝ)*Fintype.card (GridIndex b))
    (hThi : (Fintype.card C:ℝ)*Fintype.card (GridIndex b)≤K^(100*(d+2)-99))
    (hQ : 0≤Q) (hQK : Q≤K) (hG : 0<G) (hGK : G≤K)
    (haxis : ∀ i,(K^99:ℝ)≤b i)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/K^(100*(d+2)))
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*Fintype.card C/G≤F.card) :
    let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
    let T0 := ⌊T/G⌋₊
    let U := ⌊T/(⌈K^25⌉₊:ℝ)⌋₊
    ∃ g : GridDraw Z b,∃ H : RetainedGrid F g,∃ S : Finset X,
      (Fintype.card X:ℝ)/G≤(S.card:ℝ) ∧
      (∀ x∈S,(GridRowColumns H x).card=T0) ∧
      (∀ x x',x≠x'→(gridMisalignedColumns H x x').card≤d*U) ∧
      (∀ x x',x≠x'→(GridRowColumns H x∩GridRowColumns H x').card≤
        d*U+∑ k : GridIndex b,(gridCommonTupleColumns H x x' k).card) := by sorry
end GridScale
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked
abbrev Sample (N b : ℕ) := Fin b → Fin N
noncomputable def average {Ω : Type*} [Fintype Ω] (f : Ω→ℝ) : ℝ :=
  (∑ ω,f ω)/(Fintype.card Ω:ℝ)
noncomputable def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0
def witnessSets (b k : ℕ) : Finset (Finset (Fin b)) :=
  Finset.univ.powersetCard k
noncomputable def markedOccurrence {N b : ℕ} (I Ic : Finset (Fin N)) (Y : Sample N b) (D : Finset (Fin b)) (i : Fin b) : ℝ :=
  indicator (Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I)
noncomputable def Zrow {N b : ℕ} (k : ℕ) (I Ic : Finset (Fin N)) (Y : Sample N b) : ℝ :=
  ∑ D∈witnessSets b k,∑ i∈D,markedOccurrence I Ic Y D i
noncomputable def Zmark {N b : ℕ} {Row : Type*} [Fintype Row] (k : ℕ) (I Ic : Row→Finset (Fin N)) (Y : Sample N b) : ℝ :=
  ∑ x,Zrow k (I x) (Ic x) Y
end SharpSparseBases.WeightedMarked
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked
def isMatching {U V : Type*} (E : Finset (U×V)) : Prop :=
  (∀ p∈E,∀ q∈E,p.1=q.1 → p=q) ∧
  (∀ p∈E,∀ q∈E,p.2=q.2 → p=q)
end SharpSparseBases.WeightedMarked
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked
noncomputable def nuStar (N b k T ell:ℕ) : ℝ :=
  (k:ℝ)*b.choose k*((ell:ℝ)/N)*((T:ℝ)/N)^(k-1)
noncomputable def tauScale (N b k T:ℕ) : ℝ := (N:ℝ)/((b-k+1:ℕ)*T)
end SharpSparseBases.WeightedMarked
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked
theorem marked_second_moment {Row:Type*} [Fintype Row] [DecidableEq Row]
    {N b k T ell r S:ℕ} (hN:0<N) (hk:0<k) (hkb:k≤b) (hT:0<T) (he:0<ell)
    (I Ic:Row→Finset (Fin N)) (Bad:Row→Finset Row)
    (hI:∀x,(I x).card=T) (hIc:∀x,(Ic x).card≤ell) (hsub:∀x,Ic x⊆I x)
    (hdeg:∀c,(Finset.univ.filter (fun y=>c∈I y)).card≤r*ell)
    (hmark:∀c,(Finset.univ.filter (fun y=>c∈Ic y)).card≤ell)
    (hbad:∀x,(Bad x).card≤S+1) (delta:ℝ) (hd:0≤delta)
    (hinter:∀x y,y∉Bad x→((I x∩I y).card:ℝ)≤T*delta) :
    average (fun Y:Sample N b=>(Zmark k I Ic Y)^2) ≤
    let R := (Fintype.card Row:ℝ)
    let nu := nuStar N b k T ell
    let tau := tauScale N b k T
    let D := (N:ℝ)/(b-k+1:ℕ)+k*tau*r*ell+(k+k^2*tau)*tau*T
    R*nu^2*Real.exp ((k:ℝ)^2*tau*delta)*(R+D)+
      R*(S+1:ℕ)*nu*k*Real.exp (2*Real.sqrt ((k:ℝ)*b*((T:ℝ)/N))) := by sorry
end SharpSparseBases.WeightedMarked
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedGreedy
open WeightedMarked
variable {Row C : Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]
def markColumns {N : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C) (c : C) : Finset (Fin N) := I.filter (fun y=>c∈marks y)
def rowCover {N b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C) (Y : Sample N b) : Finset C :=
  (Finset.univ.filter (fun i=>Y i∈I)).biUnion (fun i=>marks (Y i))
noncomputable def Z {N b : ℕ} (k : ℕ) (I : Row→Finset (Fin N)) (marks : Row→Fin N→Finset C) (Y : Sample N b) (c : C) : ℝ :=
  Zmark k I (fun x=>markColumns (I x) (marks x) c) Y
end SharpSparseBases.WeightedGreedy
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedGreedy
open WeightedMarked
variable {Row C:Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]
theorem marked_greedy_finite {N b k g ell T:ℕ} (hN:0<N) (hk:2≤k) (hkb:k≤b) (hT:0<T) (hg:0<g) (he:0<ell) (hR:0<Fintype.card Row) (hC:0<Fintype.card C) (I:Row→Finset (Fin N)) (marks:Row→Fin N→Finset C) (hcard:∀x,(I x).card=T) (hm:∀x y,y∈I x→g≤(marks x y).card ∧ (marks x y).card≤2*g) (hdeg:∀x c,(markColumns (I x) (marks x) c).card≤ell) (ε q:ℝ) (hε0:0<ε) (hε1:ε<1) (hq:0<q) (hpen:(k.choose 2:ℝ)*(2*g*ell:ℕ)/T≤1/2) (hmoment:∀c,average (fun Y:Sample N b=>(Z k I marks Y c)^2)≤ q*((Fintype.card Row:ℝ)*nuStar N b k T ell)^2) : ∃ Y:Sample N b,∃ rows:Finset Row, (rows.card:ℝ)*((1-ε)*(g:ℝ)*k)≤(coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card ∧ ε^2*((g:ℝ)*T/ell)^2/(4*q*(Fintype.card C:ℝ))≤ (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card := by sorry
end SharpSparseBases.WeightedGreedy
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
def LogScale (N f:ℕ→ℝ) (a:ℝ) : Prop :=
  (∀ᶠ n in atTop,0<f n) ∧ Tendsto (fun n=>Real.log (f n)/Real.log (N n)) atTop (𝓝 a)
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
structure Parameters (d:ℕ) where
  N : ℕ→ℝ
  m : ℕ→ℝ
  r : ℕ→ℝ
  Wmax : ℕ→ℝ
  A : ℕ→ℝ
  W : Fin (d+1)→ℕ→ℝ
  v : ℕ→ℕ
namespace Parameters
variable {d:ℕ} (P:Parameters d)
noncomputable def L (n:ℕ) := Real.log (P.N n)
noncomputable def Pi (n:ℕ) := ∏ i,P.W i n
noncomputable def J (n:ℕ) := lowerJ (d+2) (P.N n) (P.m n) (P.Pi n)
end Parameters
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
structure GridBox (X Y : Type u) (Z : Fin d→Type u) where
  rows : Finset X
  middle : ∀ i,Finset (Z i)
  last : Finset Y
def GridBox.meets (B : GridBox X Y Z) (p : GridCell X Y Z) : Prop :=
  p.1∈B.rows ∧ (∀ i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last
noncomputable def GridBox.cost (W : Fin (d+1)→ℝ) (B : GridBox X Y Z) : ℝ :=
  B.rows.card+(∑ i : Fin d,W i.castSucc*(B.middle i).card)+W (Fin.last d)*B.last.card
variable [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]
def GridBox.covers (B : GridBox X Y Z) (E : C→Finset (GridCell X Y Z)) (S : Finset C) : Prop :=
  ∀ c∈S,∃ p∈E c,B.meets p
variable [DecidableEq C]
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic
theorem bounded_word_families_upper {d : ℕ} (N : ℕ→ℕ) (C : ℕ→Type) [∀ n,Fintype (C n)] [∀ n,DecidableEq (C n)] (E : ∀ n,C n→Finset (Fin (d+2)→Fin (N n))) (c : ℝ) (hc : 0<c) (K : ℕ) (hNpos : ∀ n,0<N n) (hsize : ∀ n a,c*(N n:ℝ)^(d+1)≤(E n a).card) (hK : ∀ n a (i : Fin (d+2)) (p : {j : Fin (d+2) // j≠i}→Fin (N n)), ((E n a).filter (fun w=>deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin (N n)) i w=p)).card≤K)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<Fintype.card (C n))
    (hu : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : GridBox (Fin (N n)) (Fin (N n)) (fun _ : Fin d=>Fin (N n)),
      (∀ a : C n,∃ w∈E n a,w 0∈B.rows ∧ (∀ i,w i.castSucc.succ∈B.middle i) ∧
        w (Fin.last (d+1))∈B.last) ∧
      B.cost (fun _=>1)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (C n)) := by sorry
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
theorem deleted_group_pairs_upper (G : ℕ→Type) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (A : ∀ n,Finset (G n)) (E : ∀ n,↥(A n)→Finset (G n×G n)) (c : ℝ) (hc : 0<c) (hc1 : c≤1) (hpair : ∀ n a p,p∈E n a→p.1*p.2=a.val) (hsize : ∀ n a,c*Fintype.card (G n)≤(E n a).card) (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) (hm : ∀ᶠ n in atTop,0<(A n).card) (hu : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card) atTop atTop) (hus : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card/log (Fintype.card (G n):ℝ)) atTop (𝓝 0)) : ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ X Y : Finset (G n), (∀ a : ↥(A n),∃ p∈E n a,p.1∈X ∧ p.2∈Y) ∧ ((X.card:ℝ)+Y.card)≤(1+δ)*sparseScale 2 (Fintype.card (G n)) (A n).card := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d → Type u}
abbrev UnweightedSample (Z : Fin d → Type u) (Last : Type u) (b : ℕ) :=
  (∀ i, Fin b → Z i) × (Fin b → Last)
abbrev UnweightedWitness (A : Type u) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k}, Fin (d+1) → ({a // a ∈ S.val} ↪ Fin b)
def witnessSuccess (T : SolvedTable X A Z Last) (x : X) (w : UnweightedWitness A d b k) (sample : UnweightedSample Z Last b) : Prop :=
  ∀ a : {a // a ∈ w.1.val},
    sample.2 (w.2 (Fin.last d) a) =
      T.F x a.val (fun i => sample.1 i (w.2 i.castSucc a))
abbrev MarkedWitness (A : Type u) [DecidableEq A] (a : A) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k ∧ a ∈ S}, Fin (d+1) → ({c // c ∈ S.val} ↪ Fin b)
def forgetMark [DecidableEq A] {a : A} (w : MarkedWitness A a d b k) : UnweightedWitness A d b k :=
  ⟨⟨w.1.val,w.1.property.1⟩,w.2⟩
noncomputable def rowMarkedCount [Fintype A] [DecidableEq A] (T : SolvedTable X A Z Last) (x : X) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  by classical exact ∑ w : MarkedWitness A a d b k, if witnessSuccess T x (forgetMark w) sample then 1 else 0
noncomputable def totalMarkedCount [Fintype X] [Fintype A] [DecidableEq A] (T : SolvedTable X A Z Last) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  ∑ x, rowMarkedCount (k:=k) T x a sample
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
open scoped Pointwise
universe u
def pairBox {G : Type u} (R C : Finset G) : Box (fun _ : Fin 2 => G) :=
  fun i => if i=0 then R else C
end FiniteFifty
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
variable [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
variable [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
noncomputable def markedLeftOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y a c
noncomputable def markedRightOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y c a
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [Nonempty Y] [DecidableEq Y]
noncomputable def rowWitnessMean (A Y : Type u) [Fintype A] [Fintype Y] (d b k : ℕ) : ℝ :=
  ((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(d+1)/(Fintype.card Y:ℝ)^k
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
noncomputable def matchingFamily : Finset (Finset (U×V)) :=
  by classical exact Finset.univ.filter isMatching
noncomputable def matchingPolynomial (w : U×V→ℝ) : ℝ :=
  ∑ M∈matchingFamily,∏ p∈M,w p
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}
abbrev DrawSlot (d b : ℕ) := (Fin d×Fin b) ⊕ Fin b
abbrev DrawAlphabet (Z : Fin d→Type u) (Last : Type u) : DrawSlot d b→Type u :=
  fun | .inl p => Z p.1 | .inr _ => Last
noncomputable instance [∀ i,Fintype (Z i)] [Fintype Last] (s : DrawSlot d b) :
    Fintype (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance
instance [∀ i,Nonempty (Z i)] [Nonempty Last] (s : DrawSlot d b) :
    Nonempty (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance
abbrev PairTest (w₁ w₂ : UnweightedWitness A d b k) :=
  ({a // a∈w₁.1.val}) ⊕ ({a // a∈w₂.1.val})
variable (w₁ w₂ : UnweightedWitness A d b k)
def pairTestPosition (t : PairTest w₁ w₂) (i : Fin (d+1)) : Fin b :=
  match t with
  | .inl a => w₁.2 i a
  | .inr a => w₂.2 i a
def pairTestSlot (t : PairTest w₁ w₂) (i : Fin d ⊕ Unit) : DrawSlot d b :=
  match i with
  | .inl j => .inl (j,pairTestPosition w₁ w₂ t j.castSucc)
  | .inr _ => .inr (pairTestPosition w₁ w₂ t (Fin.last d))
def pairTestSlots (t : PairTest w₁ w₂) : Finset (DrawSlot d b) :=
  Finset.univ.image (pairTestSlot w₁ w₂ t)
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}
variable (w₁ w₂ : UnweightedWitness A d b k)
def FullTestPair (t q : PairTest w₁ w₂) : Prop :=
  ∀ j,pairTestPosition w₁ w₂ t j=pairTestPosition w₁ w₂ q j
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u v
variable {I : Type u} {T : Type v} [DecidableEq I] [DecidableEq T]
def slotEndpoints (slot : T→Finset I) (C : Finset T) (i : I) : Finset T :=
  C.filter fun t => i∈slot t
def sharedSlots [Fintype I] (slot : T→Finset I) (C : Finset T) : Finset I :=
  Finset.univ.filter fun i => 2 ≤ (slotEndpoints slot C i).card
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {A : Type u} {d b k : ℕ} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)
def ClosedPairComponent (C : Finset (PairTest w₁ w₂)) : Prop :=
  ∀ t∈C,pairTestSlots w₁ w₂ t ⊆ sharedSlots (pairTestSlots w₁ w₂) C
theorem closed_nonfull_edges_ge (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C) (hnonempty : C.Nonempty) (hnofull : ∀ t∈C,∀ q∈C,t≠q→¬FullTestPair w₁ w₂ t q) : 2*(d+1) ≤ (sharedSlots (pairTestSlots w₁ w₂) C).card := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {A : Type u} {d b k : ℕ} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)
abbrev TestLeft (w : UnweightedWitness A d b k) := {a // a∈w.1.val}
noncomputable def fullPairMatching (C : Finset (PairTest w₁ w₂)) : Finset (TestLeft w₁ × TestLeft w₂) :=
  by classical exact Finset.univ.filter (fun p =>
    Sum.inl p.1∈C ∧ Sum.inr p.2∈C ∧ FullTestPair w₁ w₂ (.inl p.1) (.inr p.2))
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]
variable (w₁ w₂ : UnweightedWitness A d b k)
variable (T : SolvedTable X A Z Last) (x y : X)
noncomputable def pairFullWeight (p : TestLeft w₁ × TestLeft w₂) : ℝ :=
  (Fintype.card Last:ℝ)*overlapG T x y p.1.val p.2.val
theorem joint_witness_component_bound (Q : ℝ) (hQ : 1≤Q) (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) : (d+1)*(fullPairMatching w₁ w₂ Finset.univ).card ≤ (sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card ∧ uniformProb (fun s => witnessSuccess T x w₁ s ∧ witnessSuccess T y w₂ s) * (Fintype.card Last:ℝ)^(2*k) ≤ (Q^2*(Fintype.card Last:ℝ)^(1/(2*((d+1):ℝ))))^ ((sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card-(d+1)*(fullPairMatching w₁ w₂ Finset.univ).card) * ∏ p∈fullPairMatching w₁ w₂ Finset.univ,pairFullWeight w₁ w₂ T x y p := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]
noncomputable def overlapLoss (d b k : ℕ) (N Q : ℝ) : ℝ :=
  if d=0 then 1 else (1+Q^2*N^(1/(2*((d+1):ℝ)))/((b-k+1:ℕ):ℝ))^((d+1)*k*k)
theorem injection_mean_bound (T : SolvedTable X A Z Last) (x y : X) (U V : {S : Finset A // S.card=k}) (hkb : k≤b) (Q : ℝ) (hQ : 1≤Q) (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) : uniformMean (fun f : Fin (d+1)→({a // a∈U.val} ↪ Fin b) => uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) => uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧ witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s))) * (Fintype.card Last:ℝ)^(2*k) ≤ overlapLoss d b k (Fintype.card Last) Q * matchingPolynomial (fun p : {a // a∈U.val} × {a // a∈V.val} => ((Fintype.card Last:ℝ)/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u} [Fintype A] [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [DecidableEq Y] [Nonempty Y]
theorem unweighted_ordinary_pair (T : SolvedTable X A Z Y)
    (x y : X) (hxy : x≠y) (a : A) (hk : 0<k) (hkb : k≤b)
    (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hH : overlapTotal T x y≤H) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    uniformMean (fun t : UnweightedSample Z Y b =>
      rowMarkedCount (k:=k) T x a t*rowMarkedCount (k:=k) T y a t) ≤
      (rowWitnessMean A Y d b k)^2*overlapLoss d b k (Fintype.card Y) Q*
        exp (τ*θ^2*H)*(1+τ*θ*markedLeftOverlap T x y a)*(1+τ*θ*markedRightOverlap T x y a) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A X Last : Type u} [Fintype A] [DecidableEq A]
variable {d b k : ℕ} {Z : Fin d→Type u}
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]
theorem unweighted_diagonal_bound (T : SolvedTable X A Z Last) (x : X) (a : A) (hk:0<k) (hkb:k≤b) (Q:ℝ) (hQ:1≤Q) (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) : uniformMean (fun s : UnweightedSample Z Last b => (rowMarkedCount (k:=k) T x a s)^2) ≤
      rowWitnessMean A Last d b k * overlapLoss d b k (Fintype.card Last) Q *
      min (Real.exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))
      (Real.exp (2*Real.sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
open scoped Pointwise
universe u
variable {X A Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A]
theorem latin_finite_fifty_verified {G A : Type u} [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] [Nonempty G] (T : LatinTable (fun _ : Fin 2 => G) A) (hN : 3≤Fintype.card G) (S : Finset A) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) : ∃ B : Box (fun _ : Fin 2 => G), Covers T.map B S ∧ (unitCost B:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by sorry
theorem group_finite_fifty_verified {G : Type u} [Group G] [Fintype G] [DecidableEq G] (hN : 3≤Fintype.card G) (S : Finset G) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) : ∃ B : Finset G, S⊆B^2 ∧ (B.card:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by sorry
end FiniteFifty
end SharpSparseBases
end
@[expose] public section
open scoped BigOperators
open Filter Topology
namespace SharpSparseBases
def windowIntegers (base w : ℕ) (S : Finset (Fin w)) : Finset ℤ :=
  S.image (fun i ↦ (base:ℤ)+i.val)
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases
noncomputable def criticalIntegerScale (N : ℕ) : ℝ :=
  (N:ℝ)^((1:ℝ)/2)*log (log (N:ℝ))/log (N:ℝ)
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic
theorem solvedBoxUpper_actual (d : ℕ) : SolvedBoxUpper d := by sorry
theorem prime_application {e : ℕ} (N : ℕ→ℕ) (A : ℕ→Finset ℕ) (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) (hA : ∀ᶠ n in atTop,∀ a∈A n,2*(e+1)≤a ∧ a≤N n) (hm : ∀ᶠ n in atTop,0<(A n).card) (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card) atTop atTop) (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) : ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ P D : Finset ℕ, (∀ p∈P,p.Prime) ∧ PrimeShiftCovers (e+1) (↑(A n)) (↑P) (↑D) ∧ ((P.card:ℝ)+D.card)≤(1+δ)*sparseScale (e+2) (N n) (A n).card ∧ (D.card:ℝ)≤δ*sparseScale (e+2) (N n) (A n).card := by sorry
theorem thin_envelope_iff {e : ℕ} (f : ℕ→ℝ) (hf : Monotone f) (hf0 : ∀ n,0≤f n) : EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n) ↔ ∀ A : Set ℕ, (∀ a∈A,0<a) → (∀ n,(countUpTo A n:ℝ)≤f n) → ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) := by sorry
theorem thin_envelope_sufficient {e : ℕ} (f : ℕ→ℝ) (hf : EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n)) (A : Set ℕ) (hApos : ∀ a∈A,0<a) (hAf : ∀ n,(countUpTo A n:ℝ)≤f n) : ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) ∧ ∃ K : ℕ,∀ a∈A,K<a → ∃ t : Fin (e+1)→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧ ∃ y∈B,(∑ i,t i)+y=a := by sorry
theorem critical_integer_constant : ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop, (∀ A : Finset ℕ, (∀ a∈A,1≤a ∧ a≤N) → A.card=criticalTargets 2 N → ∃ B : Finset ℤ,IntBasisCovers 2 (↑(A.image Int.ofNat)) (↑B) ∧ (B.card:ℝ)≤(4+δ)*criticalIntegerScale N) ∧ (∃ A : Finset ℤ,A.card=criticalTargets 2 N ∧ (∀ a∈A,1≤a ∧ a≤(N:ℤ)) ∧ ∀ B : Finset ℤ,IntBasisCovers 2 (↑A) (↑B) → (4-δ)*criticalIntegerScale N<(B.card:ℝ)) := by sorry
theorem prime_application_typical_lower {e : ℕ} {ε : ℝ} (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ) (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) (hm : ∀ᶠ n in atTop,0<m n) (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)) atTop atTop) (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) : Tendsto (fun n ↦ uniformProbability (Fin (N n-2*(e+1)+1)) (m n) (fun S ↦ ∃ B : Finset ℤ, (B.card:ℝ)≤(1-ε)*sparseScale (e+2) (N n) (m n) ∧ IntBasisCovers (e+2) (↑(windowIntegers (2*(e+1)) (N n-2*(e+1)+1) S)) (↑B))) atTop (𝓝 0) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
universe u
def twoTuple {G : Type u} (x y : G) : Fin 2→G := Fin.cons x (fun _=>y)
def latinEdgeColour {G A : Type u} (T : LatinTable (fun _ : Fin 2=>G) A) (p : G×G) : A :=
  T.map (twoTuple p.1 p.2)
def latinMarkedEdges {G A : Type u} [Fintype G] [DecidableEq A] (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) : Finset (G×G) :=
  Finset.univ.filter (fun p=>latinEdgeColour T p∈S)
theorem latin_colour_perfect_matching {G A : Type u} [Nonempty G] (T : LatinTable (fun _ : Fin 2=>G) A) (a : A) : (∀ x : G,∃! y : G,latinEdgeColour T (x,y)=a) ∧ (∀ y : G,∃! x : G,latinEdgeColour T (x,y)=a) := by sorry
theorem latin_rainbow_pair_iff {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A] (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G) : Covers T.map (FiniteFifty.pairBox R C) S ↔ ∀ a∈S,∃ p∈latinMarkedEdges T S,p.1∈R ∧ p.2∈C ∧ latinEdgeColour T p=a := by sorry
theorem latin_exact_one_edge_per_colour {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A] (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G) (hcov : Covers T.map (FiniteFifty.pairBox R C) S) : ∃ E : Finset (G×G), E⊆latinMarkedEdges T S ∧ (∀ p∈E,p.1∈R ∧ p.2∈C) ∧ E.card=S.card ∧ (∀ a∈S,∃! p : G×G,p∈E ∧ latinEdgeColour T p=a) := by sorry
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
theorem positive_integer_two_upper (N : ℕ→ℕ) (A : ℕ→Finset ℕ) (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) (hA : ∀ᶠ n in atTop,∀ a∈A n,2≤a ∧ a≤N n) (hm : ∀ᶠ n in atTop,0<(A n).card) (hu : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card) atTop atTop) (hus : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) : ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Finset ℕ, (∀ b∈B,0<b) ∧ NatBasisCovers 2 (↑(A n)) (↑B) ∧ (B.card:ℝ)≤(1+δ)*sparseScale 2 (N n) (A n).card := by sorry
end SharpSparseBases
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}
noncomputable def budgetLambda (N m : ℝ) (t : Fin (d+1)→ℝ) : ℝ :=
  Real.log (N*Real.log N/(m*∏ i,t i))
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}
def BudgetRange (N m : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ) : Prop :=
  Tendsto N atTop atTop ∧ LogScale N m (1/(d+2:ℕ)) ∧
  (∀ i,∀ᶠ n in atTop,0<t i n) ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)) atTop atTop ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n)) atTop (𝓝 0) ∧
  Tendsto (fun n=>(∑ i,t i n)/(m n*budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n))) atTop (𝓝 0)
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}
noncomputable def prescribedRowRaw (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℝ :=
  (1-ε)*((d+2:ℕ):ℝ)/(d+1:ℕ)*m*budgetLambda N m t/Real.log N
noncomputable def prescribedRowBudget (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℕ :=
  ⌊prescribedRowRaw N m t ε⌋₊
theorem prescribed_budget_probability_tendsto_zero (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ) (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ))) {ε : ℝ} (he : 0<ε) (he' : ε<1) (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) : Tendsto (fun n=>uniformProbability (Fin (N n)) (m n) (fun S=>∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)), (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧ (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by sorry
theorem prescribed_budget_exists_hard (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ) (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ))) {ε : ℝ} (he : 0<ε) (he' : ε<1) (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) : ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=m n ∧ ¬∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)), (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧ (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S := by sorry
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d:ℕ} (P:Parameters d)
theorem weighted_cover_upper_of_source (R Q Δ:ℕ→ℝ) (hNtop:Tendsto P.N atTop atTop) (hmpos:∀ᶠ n in atTop,0<P.m n) (hW:∀i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n) (hWscale:∀i,LogScale P.N (P.W i) 0) (hmax:∀ᶠ n in atTop,∃i,P.Wmax n=P.W i n) (hJ:Tendsto P.J atTop atTop) (hJsmall:Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0)) (hΔ:∀ᶠ n in atTop,1≤Δ n) (hΔsmall:Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0)) (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0) (N:ℕ→ℕ) (X C:ℕ→Type) (Z:ℕ→Fin d→Type) [∀n,Fintype (X n)] [∀n,DecidableEq (X n)] [∀n,Fintype (C n)] [∀n,DecidableEq (C n)] [∀n i,Fintype (Z n i)] [∀n i,DecidableEq (Z n i)] [∀n i,Nonempty (Z n i)] (E:∀n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n))) (μ:∀ n, C n→GridCell (X n) (Fin (N n)) (Z n)→ℝ) (hN:∀n,(N n:ℝ)=P.N n) (hm:∀n,(Fintype.card (C n):ℝ)=P.m n) (hRn:∀n,(Fintype.card (X n):ℝ)=R n) (hRN:∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤P.N n) (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n) (hμ:∀n c,RequestMass (E n c) (μ n c)) (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (X n) (Fin (N n)) (Z n), B.covers (E n) Finset.univ ∧
      B.cost (fun i=>P.W i n)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by sorry
end SharpSparseBases.WeightedAsymptotic.Parameters
end
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}
theorem prescribed_budget_upper (N m R Q Δ : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ) (H : BudgetRange N m t) (hΔ : ∀ᶠ n in atTop,1≤Δ n) (hΔsmall : Tendsto (fun n=>Real.log (Δ n)/budgetLambda (N n) (m n) (fun i=>t i n)) atTop (𝓝 0)) (hR : LogScale N R 1) (hQ : LogScale N Q 0) (NN : ℕ→ℕ) (X C : ℕ→Type) (Z : ℕ→Fin d→Type) [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)] [∀ n,Fintype (C n)] [∀ n,DecidableEq (C n)] [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)] (E : ∀ n,C n→Finset (GridCell (X n) (Fin (NN n)) (Z n))) (μ : ∀ n,C n→GridCell (X n) (Fin (NN n)) (Z n)→ℝ) (hN : ∀ n,(NN n:ℝ)=N n) (hm : ∀ n,(Fintype.card (C n):ℝ)=m n) (hRn : ∀ n,(Fintype.card (X n):ℝ)=R n) (hRN : ∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤N n) (hZ : ∀ᶠ n in atTop,∀ i,1/(Fintype.card (Z n i):ℝ)≤Q n/N n) (hμ : ∀ n c,RequestMass (E n c) (μ n c)) (hcoll : ∀ᶠ n in atTop,∀ c i,collisionProbability (fun j=>gridDelete (X:=X n) (Y:=Fin (NN n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,∃ B : GridBox (X n) (Fin (NN n)) (Z n), B.covers (E n) Finset.univ ∧
      (B.rows.card:ℝ)≤(1+η)*((d+2:ℕ):ℝ)/(d+1:ℕ)*m n*
        budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n) ∧
      (∀ i : Fin d,(B.middle i).card≤t i.castSucc n) ∧ (B.last.card:ℝ)≤t (Fin.last d) n := by sorry
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
noncomputable def squareColumnRaw (a N : ℝ) : ℝ := N^((1:ℝ)/2)/(log N)^a
noncomputable def squareColumnCap (a N : ℝ) : ℕ := ⌊squareColumnRaw a N⌋₊
end SharpSparseBases.WeightedAsymptotic
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped BigOperators Pointwise
universe u v
noncomputable def minCost (P : ℕ→Prop) : ℕ := by
  classical exact if h : ∃ q,P q then Nat.find h else 0
noncomputable def boxMin {h : ℕ} {G A : Type u} [DecidableEq A] (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Box (fun _ : Fin h=>G),Covers T B S ∧ unitCost B=q)
noncomputable def commonMin {h : ℕ} {G A : Type u} [DecidableEq A] (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Finset G,Covers T (commonBox B) S ∧ B.card=q)
noncomputable def worstCosts {A : Type u} [Fintype A] (m : ℕ) (cost : Finset A→ℕ) : ℕ :=
  (mSubsets A m).sup cost
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped Pointwise
universe u
def FullSparseUpper (h : ℕ) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n) : Prop :=
  ∀ row : Fin h,∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
    ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
      (unitCost B:ℝ)≤(1+ε)*sparseValue h (Fintype.card (G n)) (m n) ∧
      (otherCost row B:ℝ)≤ε*sparseValue h (Fintype.card (G n)) (m n)
noncomputable def groupBasisMin {G : Type u} [Group G] [DecidableEq G] (h : ℕ) (S : Finset G) : ℕ :=
  minCost (fun q=>∃ B : Finset G,S⊆B^h ∧ B.card=q)
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic
theorem prescribed_square_upper_uniform (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ) (hNp : ∀ n,0<N n) (T : ∀ n,LatinTable (fun _ : Fin 2=>Fin (N n)) (Fin (N n))) (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) : ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∀ S : Finset (Fin (N n)), S.card=criticalTargets 2 (N n) → ∃ B : Box (fun _ : Fin 2=>Fin (N n)),Covers (T n).map B S ∧ (B 1).card≤squareColumnCap a (N n) ∧ ((B 0).card:ℝ)≤(2*(1+a)+δ)*criticalIntegerScale (N n) := by sorry
end SharpSparseBases
end
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic
theorem prescribed_square_probability_tendsto_zero (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n)) (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) : Tendsto (fun n=>uniformProbability (Fin (N n)) (criticalTargets 2 (N n)) (fun S=>∃ B : Box (fun _ : Fin 2=>Fin (N n)), ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧ (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by sorry
theorem prescribed_square_exists_hard (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n)) (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n) ∧ ¬∃ B : Box (fun _ : Fin 2=>Fin (N n)), ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧ (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped Pointwise
universe u
noncomputable def criticalScale (h : ℕ) (N : ℝ) : ℝ :=
  N^((1:ℝ)/h)*log (log N)/log N
noncomputable def worstCostsAtMost {A : Type u} [Fintype A] (m : ℕ) (cost : Finset A→ℕ) : ℕ := (smallLists A m).sup cost
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u
theorem fullLatin_upper_actual (e : ℕ) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)] (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n)) (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n)) (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) : FullSparseUpper (e+2) G m (fun n=>(T n).map) := by sorry
theorem fullLatin_sharp_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let V : ℕ→ℝ := fun n=>sparseValue (e+2) (Fintype.card (G n)) (m n)
    ∀ c : Bool,
      let cost : ∀ n,Finset (G n)→ℕ := fun n S=>if c then commonMin (T n).map S else boxMin (T n).map S
      Tendsto (fun n=>(worstCosts (m n) (cost n):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(cost n S:ℝ)/V n ∧ (cost n S:ℝ)/V n≤1+ε)) atTop (𝓝 1) := by sorry
theorem group_critical_worst_actual (e : ℕ) (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) : Tendsto (fun n=>(worstCostsAtMost (criticalTargets (e+2) (Fintype.card (G n))) (groupBasisMin (G:=G n) (e+2)):ℝ)/criticalScale (e+2) (Fintype.card (G n))) atTop
      (𝓝 (((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))) := by sorry
theorem fullLatin_balanced_actual (e : ℕ) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)] (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n)) (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n)) (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) : ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→ ∃ B : Box (fun _ : Fin (e+2)=>G n),Covers (T n).map B S ∧ ∀ i,((B i).card:ℝ)≤(1+ε)*sparseValue (e+2) (Fintype.card (G n)) (m n)/(e+2:ℕ) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u
theorem group_critical_typical_actual (e : ℕ) (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) : ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (criticalTargets (e+2) (Fintype.card (G n))) (fun S=> (1-ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))≤ (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n)) ∧ (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n))≤ (1+ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ)))) atTop (𝓝 1) := by sorry
theorem balanced_sides_lower_probability {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)] (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n) (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n)) (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) : Tendsto (fun n=>uniformProbability (G n) (m n) (fun S=> ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧ ∀ i,((B i).card:ℝ)≤(1-ε)*sparseValue h (Fintype.card (G n)) (m n)/h)) atTop (𝓝 0) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u
theorem permutations_critical_upper (N : ℕ→ℕ) (hNpos : ∀ n,0<N n) (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (perm : ∀ n,Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n))) : ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∃ R C : Finset (Fin (N n)), (∀ a,∃ x∈R,perm n a x∈C) ∧ ((R.card:ℝ)+C.card)≤(4+ε)*criticalScale 2 (N n) := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u
theorem group_two_worst_actual (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) : Tendsto (fun n=>(worstCostsAtMost ⌊sqrt (Fintype.card (G n):ℝ)⌋₊ (groupBasisMin (G:=G n) 2):ℝ)/
      (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)))
      atTop (𝓝 4) := by sorry
theorem group_two_typical_actual (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) : ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) ⌊sqrt (Fintype.card (G n):ℝ)⌋₊ (fun S=> (1-ε)*4≤(groupBasisMin 2 S:ℝ)/ (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)) ∧ (groupBasisMin 2 S:ℝ)/ (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ))≤(1+ε)*4)) atTop (𝓝 1) := by sorry
theorem permutations_hard_leading (N : ℕ→ℕ) (hNp : ∀ n,0<N n) (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) : ∀ ε : ℝ,0<ε→∀ᶠ n in atTop, ∃ perms : Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n)), ∀ R C : Finset (Fin (N n)), (∀ a,∃ x∈R,perms a x∈C)→ (4-ε)*criticalScale 2 (N n)<(R.card:ℝ)+C.card := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open scoped BigOperators
abbrev CrossDraw (N:ℕ) := UnweightedSample (fun _ : Fin 1=>ZMod N) (ZMod N) 2
def crossedEquations {N:ℕ} (a c:ZMod N) (s:CrossDraw N) : Prop :=
  s.2 0=s.1 0 0+a ∧ s.2 1=s.1 0 1+c ∧
  s.2 1=s.1 0 0+c ∧ s.2 0=s.1 0 1+a
theorem crossedEquations_probability {N:ℕ} [NeZero N] (a c:ZMod N) : uniformProb (crossedEquations a c) = 1/(N:ℝ)^3 := by sorry
def crossedAdditionTable (N:ℕ) : SolvedTable (ZMod N) (ZMod N) (fun _ : Fin 1=>ZMod N) (ZMod N) where
  F x a z:=x+(z 0+a)
  injective_row _ _ _ _ h:=add_right_cancel h
  injective_target _ _ _ _ h:=add_left_cancel (add_left_cancel h)
  injective_middle x a z i y y' h:=by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simpa using add_right_cancel (add_left_cancel h)
def crossedTargets {N:ℕ} (a c:ZMod N) (hne:a≠c) : {S:Finset (ZMod N) // S.card=2} :=
  ⟨{a,c},by simp [hne]⟩
def crossedPosition {N:ℕ} (a c:ZMod N) (hne:a≠c) : {x // x∈(crossedTargets a c hne).val} ↪ Fin 2 where
  toFun x:=if x.val=a then 0 else 1
  inj' := by
    intro x y h
    apply Subtype.ext
    have hx : x.val=a ∨ x.val=c := by simpa [crossedTargets] using x.property
    have hy : y.val=a ∨ y.val=c := by simpa [crossedTargets] using y.property
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp_all [Ne.symm hne]
def crossedWitnessFirst {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne,fun _=>crossedPosition a c hne⟩
def crossedWitnessSecond {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne, fun i => @ite _ (i = (0 : Fin (1+1))) (instDecidableEqFin (1+1) i 0)
    ((crossedPosition a c hne).trans (@Equiv.swap (Fin 2) (instDecidableEqFin 2) 0 1).toEmbedding)
    (crossedPosition a c hne)⟩
theorem crossedWitness_bound_attained {N:ℕ} [NeZero N] (a c:ZMod N) (hne:a≠c) : uniformProb (fun s=>witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s ∧ witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessSecond a c hne) s)*(N:ℝ)^4 = ((1:ℝ)^2*(N:ℝ)^(1/(2*(2:ℝ))))^4 := by sorry
end SharpSparseBases
end
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [DecidableEq Y] [Nonempty Y]
theorem markedSecondMoment_verified (T : SolvedTable X A Z Y) (a : A)
    (hk : 0<k) (hkb : k≤b) (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (S : ℕ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hbad : ∀ x, ((Finset.univ.filter fun y : X=>y≠x ∧ H<overlapTotal T x y).card)<S) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    let D := overlapLoss d b k (Fintype.card Y) Q
    let M := min (exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ))))
      (exp (2*sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ)))))
    let μ := (Fintype.card X:ℝ)*rowWitnessMean A Y d b k
    uniformMean (fun t : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a t)^2)≤
      D*(exp (τ*θ^2*H)*(1+(Fintype.card A:ℝ)/(Fintype.card X:ℝ)*(2*τ*θ+τ^2*θ^2))+
        ((S:ℝ)+1)*M/μ)*μ^2 := by sorry
end SharpSparseBases
end
