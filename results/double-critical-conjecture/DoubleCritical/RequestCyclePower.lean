module

public import DoubleCritical.RequestArrowObstruction
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
import Lean.Elab.Tactic.Omega

/-! The cycle-power example immediately after Lemma 9.3. -/
@[expose] public section
namespace DoubleCritical

open scoped BigOperators

/-- On n+1 cyclic vertices, join distinct vertices at cyclic distance < r.
The zero jump is ignored by Mathlib's irreflexive fromRel construction. -/
def requestCyclePower (n r : ℕ) : SimpleGraph (Fin (n+1)) :=
  SimpleGraph.fromRel (fun x y : Fin (n+1) => (x-y).val < r)

theorem requestCyclePower_adj_ordered (n r : ℕ) {x y : Fin (n+1)}
    (hxy : x.val < y.val) :
    (requestCyclePower n r).Adj x y ↔
      y.val-x.val < r ∨ n+1-(y.val-x.val) < r := by
  have h1 : (y-x).val = y.val-x.val := Fin.sub_val_of_le hxy.le
  have h2' := Fin.coe_int_sub_eq_ite x y
  have hun : ¬ y ≤ x := Nat.not_le_of_lt hxy
  rw [ite_eq_right hun] at h2'
  have hx := x.isLt
  have hy := y.isLt
  have h2 : (x-y).val = n+1-(y.val-x.val) := by omega
  have hn : x ≠ y := fun he => (Nat.ne_of_lt hxy) (congrArg (fun z : Fin (n+1) => z.val) he)
  change x≠y ∧ ((x-y).val<r ∨ (y-x).val<r) ↔ _
  rw [h1,h2]
  simp [hn,or_comm]


/-- Exact modular-difference invariance under a cyclic translation. -/
theorem requestCyclePower_adj_translate (n r : ℕ) (x y z : Fin (n+1)) :
    (requestCyclePower n r).Adj (x+z) (y+z) ↔
    (requestCyclePower n r).Adj x y := by
  change (x+z≠y+z ∧ (((x+z)-(y+z)).val<r ∨ ((y+z)-(x+z)).val<r)) ↔
    (x≠y ∧ ((x-y).val<r ∨ (y-x).val<r))
  simp only [add_sub_add_right_eq_sub]
  constructor
  · rintro ⟨hne,h⟩
    exact ⟨fun he => hne (congrArg (fun u : Fin (n+1) => u+z) he),h⟩
  · rintro ⟨hne,h⟩
    exact ⟨fun he => hne (add_right_cancel he),h⟩

/-- Translation is an exact graph automorphism of the circulant. -/
def requestCycle_translate (n r : ℕ) (z : Fin (n+1)) :
    requestCyclePower n r ≃g requestCyclePower n r where
  toFun x := x+z
  invFun x := x-z
  left_inv x := add_sub_cancel_right x z
  right_inv x := sub_add_cancel x z
  map_rel_iff' := by
    intro x y
    exact requestCyclePower_adj_translate n r x y z

/-- The stable-set interval-packing bound in the manuscript: disjoint cyclic
intervals of length r, one beginning at each vertex of a stable set. -/
theorem requestCycle_stable_card (a r : ℕ) (ha : 2≤a) (hr : 2≤r)
    (S : Set (Fin (a*r+1)))
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ (requestCyclePower (a*r) r).Adj x y) :
    Nat.card S ≤ a := by
  have hrm : r ≤ a*r := by
    have h := Nat.mul_le_mul_right r (show 1≤a by omega)
    simpa only [one_mul] using h
  let c : Fin r → Fin (a*r+1) := fun i => ⟨i.val,by have hi := i.isLt; omega⟩
  let f : S × Fin r → Fin (a*r+1) := fun p => p.1.val+c p.2
  have hf : Function.Injective f := by
    intro p q he
    change p.1.val+c p.2=q.1.val+c q.2 at he
    have hbase : p.1.val=q.1.val := by
      by_contra hn
      have hdiff : p.1.val-q.1.val=c q.2-c p.2 := by
        calc
          p.1.val-q.1.val = (p.1.val+c p.2)-(q.1.val+c p.2) :=
            (add_sub_add_right_eq_sub _ _ _).symm
          _ = (q.1.val+c q.2)-(q.1.val+c p.2) := by rw [he]
          _ = c q.2-c p.2 := add_sub_add_left_eq_sub _ _ _
      have hrev : q.1.val-p.1.val=c p.2-c q.2 := by
        calc
          q.1.val-p.1.val = (q.1.val+c q.2)-(p.1.val+c q.2) :=
            (add_sub_add_right_eq_sub _ _ _).symm
          _ = (p.1.val+c p.2)-(p.1.val+c q.2) := by rw [← he]
          _ = c p.2-c q.2 := add_sub_add_left_eq_sub _ _ _
      apply hs p.1.val p.1.property q.1.val q.1.property
      change p.1.val≠q.1.val ∧
        ((p.1.val-q.1.val).val<r ∨ (q.1.val-p.1.val).val<r)
      refine ⟨hn,?_⟩
      rw [hdiff,hrev]
      by_cases hh : p.2.val≤q.2.val
      · left
        have hle : c p.2≤c q.2 := hh
        rw [Fin.sub_val_of_le hle]
        change q.2.val-p.2.val<r
        exact lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt
      · right
        have hle : c q.2≤c p.2 := Nat.le_of_lt (Nat.lt_of_not_ge hh)
        rw [Fin.sub_val_of_le hle]
        change p.2.val-q.2.val<r
        exact lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt
    rw [hbase] at he
    have hc : c p.2=c q.2 := add_left_cancel he
    apply Prod.ext
    · exact Subtype.ext hbase
    · exact Fin.ext (congrArg (fun x : Fin (a*r+1) => x.val) hc)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at hcard
  by_contra hn
  have hbig : (a+1)*r ≤ Nat.card S*r :=
    Nat.mul_le_mul_right r (show a+1≤Nat.card S by omega)
  rw [Nat.add_mul,one_mul] at hbig
  omega

/-- The chromatic lower bound follows from the stable-set bound, partitioning
all n=ar+1 vertices into the classes of a coloring. -/
theorem requestCycle_chi_lower (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    r+1 ≤ chi (requestCyclePower (a*r) r) := by
  classical
  let G := requestCyclePower (a*r) r
  let k := chi G
  obtain ⟨C⟩ := colorable_chi G
  let Y (i : Fin k) : Type := {x : Fin (a*r+1) // C x=i}
  let e : Fin (a*r+1) ≃ (Σ i : Fin k, Y i) :=
    { toFun := fun x => ⟨C x,⟨x,rfl⟩⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i,x,hx⟩
        subst i
        rfl }
  have hclass (i : Fin k) : Nat.card (Y i)≤a := by
    have hs : ∀ x ∈ {x : Fin (a*r+1) | C x=i},
         ∀ y ∈ {x : Fin (a*r+1) | C x=i}, ¬G.Adj x y := by
      intro x hx y hy hadj
      exact C.valid hadj ((show C x=i from hx).trans (show C y=i from hy).symm)
    have hc := requestCycle_stable_card a r ha hr {x | C x=i} hs
    exact hc
  have hsum : a*r+1 = ∑ i : Fin k, Nat.card (Y i) := by
    simpa only [Nat.card_fin,Nat.card_sigma] using Nat.card_congr e
  have hle : (∑ i : Fin k, Nat.card (Y i)) ≤ ∑ _i : Fin k, a :=
    Finset.sum_le_sum (fun i _ => hclass i)
  have hh : (∑ _i : Fin k, a) = k*a := by simp
  rw [← hsum,hh] at hle
  change r+1≤k
  by_contra hn
  have hm := Nat.mul_le_mul_right a (show k≤r by omega)
  rw [Nat.mul_comm r a] at hm
  omega

/-- If both retained positions have the same residue modulo r, consecutive
cyclic gaps between them are at least r on each side. -/
theorem requestCycle_equal_residue_gap (a r x y : ℕ) (hr : 0<r)
    (hx : 1≤x) (hy : y≤a*r) (hxy : x<y)
    (he : (x-1)%r=(y-1)%r) :
    r≤y-x ∧ y-x≤a*r-r := by
  let p := (x-1)/r
  let q := (y-1)/r
  have hp : (x-1)%r+p*r=x-1 := Nat.mod_add_div' _ _
  have hq : (y-1)%r+q*r=y-1 := Nat.mod_add_div' _ _
  have hqa : q<a := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  have hpq : p<q := by
    by_contra hn
    have hm := Nat.mul_le_mul_right r (show q≤p by omega)
    omega
  have hmin := Nat.mul_le_mul_right r (show p+1≤q by omega)
  have hmax := Nat.mul_le_mul_right r (show q+1≤a by omega)
  rw [Nat.add_mul,one_mul] at hmin hmax
  omega

/-- After deleting 0, color the remaining ar vertices in their linear order
with period r, using exactly the r-color palette. -/
theorem requestCycle_delete_zero_colorable (a r : ℕ) (_ha : 2≤a) (hr : 2≤r) :
    (deleteVertices (requestCyclePower (a*r) r) {0}).Colorable r := by
  let G := requestCyclePower (a*r) r
  let col : ({0}ᶜ : Set (Fin (a*r+1))) → Fin r :=
    fun x => ⟨(x.val.val-1)%r,Nat.mod_lt _ (by omega)⟩
  have hordered (x y : ({0}ᶜ : Set (Fin (a*r+1)))) (hlt : x.val.val<y.val.val)
      (he : col x=col y) : ¬G.Adj x.val y.val := by
    have hx : 1≤x.val.val := by
      by_contra hn
      exact x.property (Set.mem_singleton_iff.mpr
        (Fin.ext (show x.val.val=0 from by omega)))
    have hy : y.val.val≤a*r := Nat.le_of_lt_succ y.val.isLt
    have hm : (x.val.val-1)%r=(y.val.val-1)%r := congrArg Fin.val he
    have ⟨h1,h2⟩ := requestCycle_equal_residue_gap a r x.val.val y.val.val
      (by omega) hx hy hlt hm
    intro hab
    rcases (requestCyclePower_adj_ordered (a*r) r (x:=x.val) (y:=y.val) hlt).mp hab with hh | hh
    · omega
    · omega
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hab he
  have hne : x.val.val≠y.val.val := fun h =>
    G.ne_of_adj hab (Fin.ext h)
  by_cases ht : x.val.val<y.val.val
  · exact hordered x y ht he hab
  · exact hordered y x (by omega) he.symm hab.symm

theorem requestCycle_chi_exact (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    chi (requestCyclePower (a*r) r)=r+1 ∧
    chi (deleteVertices (requestCyclePower (a*r) r) {0})=r := by
  have hlo := requestCycle_chi_lower a r ha hr
  have hup := (chi_le_iff_colorable
    (deleteVertices (requestCyclePower (a*r) r) {0}) r).mpr
      (requestCycle_delete_zero_colorable a r ha hr)
  have hb := chi_delete_singleton_bound (requestCyclePower (a*r) r) 0
  omega

/-- Translation identifies deletion of zero with deletion of z. -/
def requestCycle_delete_translate (n r : ℕ) (z : Fin (n+1)) :
    deleteVertices (requestCyclePower n r) {0} ≃g
    deleteVertices (requestCyclePower n r) {z} where
  toFun x := ⟨x.val+z,by
    intro hz
    have he : x.val+z=0+z := by
      simpa only [zero_add] using Set.mem_singleton_iff.mp hz
    exact x.property (Set.mem_singleton_iff.mpr (add_right_cancel he))⟩
  invFun x := ⟨x.val-z,by
    intro hz
    exact x.property (Set.mem_singleton_iff.mpr (sub_eq_zero.mp (Set.mem_singleton_iff.mp hz)))⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val z)
  right_inv x := Subtype.ext (sub_add_cancel x.val z)
  map_rel_iff' := by
    intro x y
    exact requestCyclePower_adj_translate n r x.val y.val z

theorem requestCycle_vertexCritical (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    VertexCritical (requestCyclePower (a*r) r) := by
  refine ⟨⟨0⟩,?_⟩
  intro z
  have he := chi_congr (requestCycle_delete_translate (a*r) r z)
  have h := requestCycle_chi_exact a r ha hr
  omega

/-- Number the vertices retained after deleting zero, starting at its successor. -/
def requestCycle_position (n : ℕ) (i : Fin n) : ({0}ᶜ : Set (Fin (n+1))) :=
  ⟨⟨i.val+1,by have hi := i.isLt; omega⟩,by
    intro h
    have he := congrArg (fun x : Fin (n+1) => x.val) (Set.mem_singleton_iff.mp h)
    change i.val+1=0 at he
    omega⟩

theorem requestCycle_position_adj (n r : ℕ) {i j : Fin n}
    (hij : i.val<j.val) (hgap : j.val-i.val<r) :
    (deleteVertices (requestCyclePower n r) {0}).Adj
      (requestCycle_position n i) (requestCycle_position n j) := by
  change (requestCyclePower n r).Adj
    (requestCycle_position n i).val (requestCycle_position n j).val
  apply (requestCyclePower_adj_ordered n r
    (x:=(requestCycle_position n i).val) (y:=(requestCycle_position n j).val)
    (show i.val+1<j.val+1 by omega)).mpr
  exact Or.inl (show (j.val+1)-(i.val+1)<r by omega)

/-- A sequence properly coloring every r-consecutive window with r colors
must repeat after r positions: otherwise the r+1 positions inject into Fin r. -/
theorem requestCycle_window_repeat {m r : ℕ}
    (f : Fin m → Fin r)
    (hclose : ∀ x y : Fin m, x.val<y.val → y.val-x.val<r → f x≠f y)
    (i : ℕ) (hi : i+r<m) :
    f ⟨i+r,hi⟩=f ⟨i,by omega⟩ := by
  by_contra hn
  let g : Fin (r+1) → Fin r := fun j => f ⟨i+j.val,by have hj := j.isLt; omega⟩
  have hord (j k : Fin (r+1)) (hjk : j.val<k.val) : g j≠g k := by
    intro he
    by_cases hlt : k.val-j.val<r
    · exact hclose ⟨i+j.val,by have hj := j.isLt; omega⟩
        ⟨i+k.val,by have hk := k.isLt; omega⟩
        (show i+j.val < i+k.val by omega)
        (show (i+k.val)-(i+j.val)<r by omega) he
    · have hJ := j.isLt
      have hK := k.isLt
      have hj0 : j.val=0 := by omega
      have hkr : k.val=r := by omega
      have e1 : (⟨i+j.val,by omega⟩ : Fin m)=⟨i,by omega⟩ :=
        Fin.ext (show i+j.val=i from by rw [hj0,Nat.add_zero])
      have e2 : (⟨i+k.val,by omega⟩ : Fin m)=⟨i+r,hi⟩ :=
        Fin.ext (show i+k.val=i+r from by rw [hkr])
      change f ⟨i+j.val,by omega⟩=f ⟨i+k.val,by omega⟩ at he
      rw [e1,e2] at he
      exact hn he.symm
  have hginj : Function.Injective g := by
    intro j k he
    apply Fin.ext
    by_contra hne
    by_cases hlt : j.val<k.val
    · exact hord j k hlt he
    · exact hord k j (by omega) he.symm
  have hc := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_fin,Nat.card_fin] at hc
  omega

theorem requestCycle_sequence_periodic {m r : ℕ} (hr : 0<r)
    (f : Fin m → Fin r)
    (hclose : ∀ x y : Fin m, x.val<y.val → y.val-x.val<r → f x≠f y)
    (i : ℕ) (hi : i<m) :
    f ⟨i,hi⟩=f ⟨i%r,(Nat.mod_le i r).trans_lt hi⟩ := by
  revert hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hlt : i<r
    · exact congrArg f (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
    · let j := i-r
      have hjr : j+r=i := by dsimp [j]; omega
      have hj : j < i := by dsimp [j]; omega
      have hstep := requestCycle_window_repeat f hclose j (show j+r<m by omega)
      have hrec := ih j hj (hj.trans hi)
      have hmod : j%r=i%r := by
        rw [← hjr,Nat.add_mod_right]
      calc
        f ⟨i,hi⟩ = f ⟨j+r,by omega⟩ := congrArg f (Fin.ext hjr.symm)
        _ = f ⟨j,hj.trans hi⟩ := hstep
        _ = f ⟨j%r,(Nat.mod_le j r).trans_lt (hj.trans hi)⟩ := hrec
        _ = f ⟨i%r,(Nat.mod_le i r).trans_lt hi⟩ := congrArg f (Fin.ext hmod)


/-- Every optimal coloring of the linear order after deletion of zero is
the periodic residue coloring, up to an exact permutation of its r colors. -/
theorem requestCycle_delete_zero_periodic_up_to_perm (a r : ℕ) (ha : 2≤a) (hr : 2≤r)
    (C : (deleteVertices (requestCyclePower (a*r) r) {0}).Coloring
      (Fin (chi (deleteVertices (requestCyclePower (a*r) r) {0})))) :
    ∃ e : Fin r ≃ Fin (chi (deleteVertices (requestCyclePower (a*r) r) {0})),
      ∀ i : Fin (a*r), C (requestCycle_position (a*r) i)=e ⟨i.val%r,Nat.mod_lt _ (by omega)⟩ := by
  let G := requestCyclePower (a*r) r
  let k := chi (deleteVertices G {0})
  have hk : k=r := (requestCycle_chi_exact a r ha hr).2
  have hsize : r≤a*r := by
    have h := Nat.mul_le_mul_right r (show 1≤a by omega)
    simpa only [one_mul] using h
  let p : Fin k ≃ Fin r := Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_fin] using hk)
  let f : Fin (a*r) → Fin r := fun i => p (C (requestCycle_position (a*r) i))
  have hclose (i j : Fin (a*r)) (hij : i.val<j.val) (hgap : j.val-i.val<r) :
      f i≠f j := fun he =>
    C.valid (requestCycle_position_adj (a*r) r hij hgap) (p.injective he)
  let g : Fin r → Fin k := fun i => C (requestCycle_position (a*r) ⟨i.val,i.isLt.trans_le hsize⟩)
  have hord (i j : Fin r) (hij : i.val<j.val) : g i≠g j := by
    intro he
    exact C.valid (requestCycle_position_adj (a*r) r
      (i:=⟨i.val,i.isLt.trans_le hsize⟩) (j:=⟨j.val,j.isLt.trans_le hsize⟩)
      hij (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)) he
  have hginj : Function.Injective g := by
    intro i j he
    apply Fin.ext
    by_contra hn
    by_cases hlt : i.val<j.val
    · exact hord i j hlt he
    · exact hord j i (by omega) he.symm
  have hbij : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).mpr ⟨hginj,by simp only [Nat.card_fin,hk]⟩
  let e : Fin r ≃ Fin k := Equiv.ofBijective g hbij
  refine ⟨e,?_⟩
  intro i
  apply p.injective
  have h := requestCycle_sequence_periodic (show 0<r by omega) f hclose i.val i.isLt
  change p (C (requestCycle_position (a*r) i)) =
    p (C (requestCycle_position (a*r) ⟨i.val%r,(Nat.mod_lt _ (show 0<r by omega)).trans_le hsize⟩))
  exact h

/-- Every optimum after deleting zero has the successor class intersecting
the old neighborhood of zero exactly in the successor. -/
theorem requestCycle_zero_arrow (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    RequestArrow (requestCyclePower (a*r) r) 0 1 := by
  let G := requestCyclePower (a*r) r
  have hsize : r≤a*r := by
    have h := Nat.mul_le_mul_right r (show 1≤a by omega)
    simpa only [one_mul] using h
  have h0 : 0<a*r := by omega
  have hone : (1 : Fin (a*r+1)).val=1 := by
    change 1%(a*r+1)=1
    exact Nat.mod_eq_of_lt (by omega)
  let first : Fin (a*r) := ⟨0,h0⟩
  let u := requestCycle_position (a*r) first
  have hu : u.val=(1 : Fin (a*r+1)) := Fin.ext (by
    change 1=(1 : Fin (a*r+1)).val
    exact hone.symm)
  have hAdj : G.Adj 0 u.val := by
    apply (requestCyclePower_adj_ordered (a*r) r (x:=0) (y:=u.val)
      (show (0 : Fin (a*r+1)).val<u.val.val from by change 0<1; decide)).mpr
    exact Or.inl (show 1-0<r by omega)
  intro C
  have hdel := (requestCycle_chi_exact a r ha hr).2
  let e : Fin (chi (deleteVertices G {0})) ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_fin] using hdel)
  let f : Fin (a*r) → Fin r := fun i => e (C (requestCycle_position (a*r) i))
  have hclose (i j : Fin (a*r)) (hij : i.val<j.val) (hgap : j.val-i.val<r) :
      f i≠f j := fun he =>
    C.valid (requestCycle_position_adj (a*r) r hij hgap) (e.injective he)
  refine ⟨C u,⟨u,hu,rfl,hAdj⟩,?_⟩
  intro y hy hN
  have hy0 : 0<y.val.val := by
    by_contra hn
    apply y.property
    exact Set.mem_singleton_iff.mpr
      (Fin.ext (show y.val.val=0 from Nat.eq_zero_of_not_pos hn))
  let j : Fin (a*r) := ⟨y.val.val-1,by have h := y.val.isLt; omega⟩
  have hj : requestCycle_position (a*r) j=y := by
    apply Subtype.ext
    apply Fin.ext
    change (y.val.val-1)+1=y.val.val
    omega
  have he : f j=f first := by
    change e (C (requestCycle_position (a*r) j))=e (C u)
    rw [hj,hy]
  have hre := requestCycle_sequence_periodic (show 0<r by omega) f hclose j.val j.isLt
  have hm : j.val%r=0 := by
    by_contra hn
    let l : Fin (a*r) := ⟨j.val%r,(Nat.mod_le _ _).trans_lt j.isLt⟩
    have hh : f l=f first := hre.symm.trans he
    exact hclose first l (show 0<j.val%r by omega)
      (show j.val%r-0<r from by simpa only [Nat.sub_zero] using Nat.mod_lt j.val (show 0<r by omega)) hh.symm
  have hj0 : j.val=0 := by
    by_contra hn
    let q := j.val/r
    have hq : q<a := (Nat.div_lt_iff_lt_mul (show 0<r by omega)).mpr j.isLt
    have hrep : j.val=q*r := by
      have h := Nat.mod_add_div' j.val r
      rw [hm,zero_add] at h
      exact h.symm
    have hq0 : 0<q := by
      by_contra hnq
      have hh : q=0 := Nat.eq_zero_of_not_pos hnq
      rw [hh,zero_mul] at hrep
      exact hn hrep
    have hlow := Nat.mul_le_mul_right r (show 1≤q by omega)
    have hup := Nat.mul_le_mul_right r (show q+1≤a by omega)
    rw [one_mul] at hlow
    rw [Nat.add_mul,one_mul] at hup
    have hyj : y.val.val=j.val+1 := by dsimp [j]; omega
    rcases (requestCyclePower_adj_ordered (a*r) r (x:=0) (y:=y.val)
      (show (0 : Fin (a*r+1)).val<y.val.val from hy0)).mp hN with hN' | hN'
    · change y.val.val-0<r at hN'
      omega
    · change a*r+1-(y.val.val-0)<r at hN'
      omega
  apply Fin.ext
  rw [hone]
  change y.val.val-1=0 at hj0
  omega

/-- Rotation transports the actual arrow witness to every cyclic successor. -/
theorem requestCycle_successor_arrow (a r : ℕ) (ha : 2≤a) (hr : 2≤r)
    (z : Fin (a*r+1)) :
    RequestArrow (requestCyclePower (a*r) r) z (1+z) := by
  let G := requestCyclePower (a*r) r
  let e := requestCycle_delete_translate (a*r) r z
  have he := chi_congr e
  let E : Fin (chi (deleteVertices G {0})) ≃ Fin (chi (deleteVertices G {z})) :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_fin] using he)
  intro C
  let D : (deleteVertices G {0}).Coloring (Fin (chi (deleteVertices G {0}))) :=
    SimpleGraph.Coloring.mk (fun x => E.symm (C (e x)))
      (fun h heq => C.valid (e.map_adj_iff.mpr h) (E.symm.injective heq))
  obtain ⟨i,⟨x,hx,hxi,hxN⟩,hi⟩ := requestCycle_zero_arrow a r ha hr D
  have htrans (v : ({0}ᶜ : Set (Fin (a*r+1)))) :
      G.Adj z (e v).val ↔ G.Adj 0 v.val := by
    change G.Adj z (v.val+z) ↔ G.Adj 0 v.val
    simpa only [zero_add] using requestCyclePower_adj_translate (a*r) r 0 v.val z
  have hxi' : C (e x)=E i := by
    change E.symm (C (e x))=i at hxi
    exact (E.symm_apply_eq.mp hxi)
  refine ⟨E i,⟨e x,?_,hxi',(htrans x).mpr hxN⟩,?_⟩
  · change x.val+z=1+z
    rw [hx]
  · intro y hy hN
    obtain ⟨v,rfl⟩ := e.toEquiv.surjective y
    have hv : D v=i := by
      change E.symm (C (e v))=i
      exact E.symm_apply_eq.mpr (show C (e v)=E i from hy)
    have hv' := hi v hv ((htrans v).mp hN)
    change v.val+z=1+z
    rw [hv']

open Fin.NatCast in
theorem requestCycle_arrows_stronglyConnected (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    RequestArrowsStronglyConnected (requestCyclePower (a*r) r) := by
  let G := requestCyclePower (a*r) r
  intro z w
  have hpath (i : ℕ) :
      Relation.ReflTransGen (RequestArrow G) z ((i : Fin (a*r+1))+z) := by
    induction i with
    | zero => simpa only [Nat.cast_zero,zero_add] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (RequestArrow G) z z)
    | succ i ih =>
      have h := Relation.ReflTransGen.tail ih
        (requestCycle_successor_arrow a r ha hr ((i : Fin (a*r+1))+z))
      have hEq : ((Nat.succ i : ℕ) : Fin (a*r+1))+z = 1+((i : Fin (a*r+1))+z) := by
        rw [Nat.cast_succ,add_comm (i : Fin (a*r+1)) 1,add_assoc]
      rw [hEq]
      exact h
  have he : (((w-z).val : ℕ) : Fin (a*r+1))=w-z := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (w-z).isLt]
  have hh := hpath (w-z).val
  rw [he,sub_add_cancel] at hh
  exact hh

/-- Exact cycle-power example of §9.3: a≥2, r=t−1≥2,
n=ar+1, chi=t, vertex-critical, and the successor directed cycle excludes F. -/
theorem example93_cycle_power (a r : ℕ) (ha : 2≤a) (hr : 2≤r) :
    (∀ S : Set (Fin (a*r+1)),
      (∀ x ∈ S, ∀ y ∈ S, ¬ (requestCyclePower (a*r) r).Adj x y) →
      Nat.card S≤a) ∧
    chi (requestCyclePower (a*r) r)=r+1 ∧
    VertexCritical (requestCyclePower (a*r) r) ∧
    (∀ z : Fin (a*r+1), RequestArrow (requestCyclePower (a*r) r) z (1+z)) ∧
    RequestArrowsStronglyConnected (requestCyclePower (a*r) r) :=
  ⟨fun S hS => requestCycle_stable_card a r ha hr S hS,
    (requestCycle_chi_exact a r ha hr).1,
    requestCycle_vertexCritical a r ha hr,
    requestCycle_successor_arrow a r ha hr,
    requestCycle_arrows_stronglyConnected a r ha hr⟩

/-- In particular no stable extension with two different neighborhoods can
have this base; this is the actual generic consequence in Lemma 9.3. -/
theorem requestCycle_excludes_extensions (a r : ℕ) (ha : 2≤a) (hr : 2≤r)
    {A : Type*} [Finite A] (N : A → Set (Fin (a*r+1)))
    (hdistinct : Function.Injective N) (htwo : ∃ x y : A, x≠y) :
    ¬ IsExtension (requestCyclePower (a*r) r) N := by
  intro h
  exact (lemma93_extension_arrows (requestCyclePower (a*r) r) N h hdistinct htwo).2.2.2
    (requestCycle_arrows_stronglyConnected a r ha hr)

end DoubleCritical
