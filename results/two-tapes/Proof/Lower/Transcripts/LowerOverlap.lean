module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Overlap accounting for the lower-bound query tree

Equation `eq:once` in §7: charge an earlier-sibling overlap to its
first later visit and recover the charging node from two consecutive visits.
-/

namespace TwoTapes.LowerOverlap

open scoped BigOperators

/-- A measured prefix with `T` replies and `t` physical transitions.
`cut s` counts transitions through reply `s`; only `s ≤ T` is used.
`scan u i` gives the position scanned on tape `i` before transition `u`. -/
structure StagedVisits (p T t : Nat) where
  cut : Nat → Nat
  cut_mono : Monotone cut
  cut_zero : cut 0 = 0
  cut_final : cut T = t
  scan : Fin t → Fin p → Int

/-- The legal internal parents, indexed by depth and position at that depth. -/
abbrev Parent (b H : Nat) := Σ d : Fin H, Fin (b ^ d.val)

/-- Length in stages of each child at depth `d + 1`. -/
def childWidth (b H n₀ : Nat) (d : Fin H) : Nat :=
  b ^ (H - (d.val + 1)) * n₀

/-- The number of replies preceding parent `v`, with query offset `q`. -/
def parentStart (b H n₀ q : Nat) (v : Parent b H) : Nat :=
  q + v.2.val * (b * childWidth b H n₀ v.1)

/-- The distinct physical cells touched after reply `lo` through reply `hi`.
The tape index is part of each cell identity. -/
def visitedBetween {p T t : Nat} (r : StagedVisits p T t) (lo hi : Nat) :
    Finset (Fin p × Int) :=
  ((Finset.univ : Finset (Fin t × Fin p)).filter
    (fun x => r.cut lo ≤ x.1.val ∧ x.1.val < r.cut hi)).image
      (fun x => (x.2, r.scan x.1 x.2))

/-- The cells visited both in child `j` and in one of its earlier siblings. -/
def siblingOverlap {p T t : Nat} (r : StagedVisits p T t)
    (b H n₀ q : Nat) (v : Parent b H) (j : Fin b) : Finset (Fin p × Int) :=
  let lo := parentStart b H n₀ q v
  let w := childWidth b H n₀ v.1
  let mid := lo + j.val * w
  let hi := mid + w
  visitedBetween r lo mid ∩ visitedBetween r mid hi

/-- One visit is in an earlier sibling and the other in the indicated child.
Here both stage ordinals have the query's starting offset removed. -/
private def RadixStraddle {b H : Nat} (n₀ x y : Nat) (v : Parent b H)
    (j : Fin b) : Prop :=
  let w := childWidth b H n₀ v.1
  v.2.val * (b * w) ≤ x ∧
    x < (v.2.val * b + j.val) * w ∧
    (v.2.val * b + j.val) * w ≤ y ∧
    y < (v.2.val * b + j.val + 1) * w

private theorem radix_straddle_quotients {b H n₀ x y : Nat} {v : Parent b H}
    {j : Fin b} (hw : 0 < childWidth b H n₀ v.1)
    (h : RadixStraddle n₀ x y v j) :
    let w := childWidth b H n₀ v.1
    x / (b * w) = v.2.val ∧ y / (b * w) = v.2.val ∧
      x / w < v.2.val * b + j.val ∧ y / w = v.2.val * b + j.val := by
  let w := childWidth b H n₀ v.1
  change v.2.val * (b * w) ≤ x ∧ x < (v.2.val * b + j.val) * w ∧
    (v.2.val * b + j.val) * w ≤ y ∧ y < (v.2.val * b + j.val + 1) * w at h
  change x / (b * w) = v.2.val ∧ y / (b * w) = v.2.val ∧
    x / w < v.2.val * b + j.val ∧ y / w = v.2.val * b + j.val
  obtain ⟨hlo, hx, hy, hhi⟩ := h
  have hend : v.2.val * b + j.val + 1 ≤ (v.2.val + 1) * b := calc
    v.2.val * b + j.val + 1 = v.2.val * b + (j.val + 1) :=
      Nat.add_assoc _ _ _
    _ ≤ v.2.val * b + b := Nat.add_le_add_left (Nat.succ_le_of_lt j.isLt) _
    _ = (v.2.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
  have hylt : y < (v.2.val + 1) * (b * w) := by
    rw [← Nat.mul_assoc]
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right w hend)
  have hxy := lt_of_lt_of_le hx hy
  exact ⟨Nat.div_eq_of_lt_le hlo (lt_trans hxy hylt),
    Nat.div_eq_of_lt_le (le_trans hlo hxy.le) hylt,
    (Nat.div_lt_iff_lt_mul hw).2 hx, Nat.div_eq_of_lt_le hy hhi⟩

/-- Every finer parent block lies inside a coarser block's child-width grid. -/
private theorem finer_parent_dvd_child {b H n₀ : Nat} {d e : Fin H}
    (hde : d.val < e.val) :
    b * childWidth b H n₀ e ∣ childWidth b H n₀ d := by
  let k := H - (e.val + 1)
  let a := H - (d.val + 1)
  have hk : k + 1 ≤ a := by
    have he := e.isLt
    dsimp [k, a]
    omega
  have hdecomp : a = (k + 1) + (a - (k + 1)) := (Nat.add_sub_of_le hk).symm
  refine ⟨b ^ (a - (k + 1)), ?_⟩
  change b ^ a * n₀ = (b * (b ^ k * n₀)) * b ^ (a - (k + 1))
  calc
    b ^ a * n₀ = b ^ ((k + 1) + (a - (k + 1))) * n₀ :=
      congrArg (fun i : Nat => b ^ i * n₀) hdecomp
    _ = (b * (b ^ k * n₀)) * b ^ (a - (k + 1)) := by
      rw [Nat.pow_add, Nat.pow_add_one']
      ac_rfl

private theorem quotients_collapse {a c x y : Nat} (h : a ∣ c)
    (heq : x / a = y / a) : x / c = y / c := by
  obtain ⟨z, rfl⟩ := h
  simpa only [Nat.div_div_eq_div_mul] using congrArg (fun u : Nat => u / z) heq

private theorem no_two_straddle_depths {b H n₀ x y : Nat}
    {v v' : Parent b H} {j j' : Fin b} (hb : 0 < b) (hn₀ : 0 < n₀)
    (hdepth : v.1.val < v'.1.val)
    (h : RadixStraddle n₀ x y v j) (h' : RadixStraddle n₀ x y v' j') : False := by
  have hq := radix_straddle_quotients (Nat.mul_pos (Nat.pow_pos hb) hn₀) h
  have hq' := radix_straddle_quotients (Nat.mul_pos (Nat.pow_pos hb) hn₀) h'
  have heq := quotients_collapse (finer_parent_dvd_child (b := b) (n₀ := n₀) hdepth)
    (hq'.1.trans hq'.2.1.symm)
  exact (ne_of_lt hq.2.2.1) (heq.trans hq.2.2.2)

/-- Two stage ordinals determine at most one separating parent and later child. -/
private theorem radix_straddle_unique {b H n₀ x y : Nat}
    {v v' : Parent b H} {j j' : Fin b} (hb : 0 < b) (hn₀ : 0 < n₀)
    (h : RadixStraddle n₀ x y v j) (h' : RadixStraddle n₀ x y v' j') :
    v = v' ∧ j = j' := by
  have hd : v.1.val = v'.1.val := by
    rcases Nat.lt_trichotomy v.1.val v'.1.val with hlt | heq | hgt
    · exact False.elim (no_two_straddle_depths hb hn₀ hlt h h')
    · exact heq
    · exact False.elim (no_two_straddle_depths hb hn₀ hgt h' h)
  have hdepth := Fin.ext hd
  have hq := radix_straddle_quotients (Nat.mul_pos (Nat.pow_pos hb) hn₀) h
  have hq' := radix_straddle_quotients (Nat.mul_pos (Nat.pow_pos hb) hn₀) h'
  obtain ⟨d,i⟩ := v
  obtain ⟨d',i'⟩ := v'
  change d = d' at hdepth
  subst d'
  have hi : i = i' := Fin.ext (hq.1.symm.trans hq'.1)
  subst i'
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel (hq.2.2.2.symm.trans hq'.2.2.2))⟩

/-- The next completed reply boundary strictly above a measured tick exists. -/
private theorem hasLaterCut {p T t : Nat} (r : StagedVisits p T t)
    (u : Fin t) : ∃ s, u.val < r.cut s :=
  ⟨T, by simpa only [r.cut_final] using u.isLt⟩

/-- A tick belongs to the stage immediately before its first later cut. -/
private def stageAt {p T t : Nat} (r : StagedVisits p T t) (u : Fin t) : Nat :=
  Nat.find (hasLaterCut r u) - 1

private theorem stageAt_between {p T t lo hi : Nat} (r : StagedVisits p T t)
    (u : Fin t) (hlo : r.cut lo ≤ u.val) (hhi : u.val < r.cut hi) :
    lo ≤ stageAt r u ∧ stageAt r u < hi := by
  let k := Nat.find (hasLaterCut r u)
  have hk : u.val < r.cut k := Nat.find_spec (hasLaterCut r u)
  have hlow : lo < k := by
    by_contra h
    exact (Nat.not_lt_of_ge ((r.cut_mono (Nat.le_of_not_gt h)).trans hlo)) hk
  have htop : k ≤ hi := Nat.find_min' (hasLaterCut r u) hhi
  change lo ≤ k - 1 ∧ k - 1 < hi
  omega

private def childStart (b H n₀ q : Nat) (v : Parent b H) (j : Fin b) : Nat :=
  parentStart b H n₀ q v + j.val * childWidth b H n₀ v.1

private def childEnd (b H n₀ q : Nat) (v : Parent b H) (j : Fin b) : Nat :=
  childStart b H n₀ q v j + childWidth b H n₀ v.1

/-- Time spans using the exact output cuts imply a radix straddle of the stages. -/
private theorem radix_straddle_of_ticks {p T t b H n₀ q : Nat}
    (r : StagedVisits p T t) (v : Parent b H) (j : Fin b) {x y : Fin t}
    (hx : r.cut (parentStart b H n₀ q v) ≤ x.val ∧
      x.val < r.cut (childStart b H n₀ q v j))
    (hy : r.cut (childStart b H n₀ q v j) ≤ y.val ∧
      y.val < r.cut (childEnd b H n₀ q v j)) :
    RadixStraddle n₀ (stageAt r x - q) (stageAt r y - q) v j := by
  have hx' := stageAt_between r x hx.1 hx.2
  have hy' := stageAt_between r y hy.1 hy.2
  let w := childWidth b H n₀ v.1
  have hmid : childStart b H n₀ q v j = q + (v.2.val * b + j.val) * w := by
    simp only [childStart, parentStart, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, w]
  have hhi : childEnd b H n₀ q v j = q + (v.2.val * b + j.val + 1) * w := by
    change childStart b H n₀ q v j + w = _
    rw [hmid]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [hmid] at hx'
  rw [hhi, hmid] at hy'
  change q + v.2.val * (b * w) ≤ stageAt r x ∧
    stageAt r x < q + (v.2.val * b + j.val) * w at hx'
  change v.2.val * (b * w) ≤ stageAt r x - q ∧
    stageAt r x - q < (v.2.val * b + j.val) * w ∧
    (v.2.val * b + j.val) * w ≤ stageAt r y - q ∧
    stageAt r y - q < (v.2.val * b + j.val + 1) * w
  omega

/-- The transitions scanning one designated cell in a half-open time interval. -/
private def ticksAt {p T t : Nat} (r : StagedVisits p T t)
    (cell : Fin p × Int) (lo hi : Nat) : Finset (Fin t) :=
  Finset.univ.filter fun u =>
    (r.cut lo ≤ u.val ∧ u.val < r.cut hi) ∧ r.scan u cell.1 = cell.2

private theorem mem_ticksAt {p T t lo hi : Nat} {r : StagedVisits p T t}
    {cell : Fin p × Int} {u : Fin t} :
    u ∈ ticksAt r cell lo hi ↔
      (r.cut lo ≤ u.val ∧ u.val < r.cut hi) ∧ r.scan u cell.1 = cell.2 := by
  simp only [ticksAt, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem ticksAt_nonempty {p T t lo hi : Nat} {r : StagedVisits p T t}
    {cell : Fin p × Int} (h : cell ∈ visitedBetween r lo hi) :
    (ticksAt r cell lo hi).Nonempty := by
  unfold visitedBetween at h
  obtain ⟨⟨u,i⟩, hu, he⟩ := Finset.mem_image.mp h
  obtain ⟨tape,pos⟩ := cell
  have hi : i = tape := congrArg Prod.fst he
  subst i
  exact ⟨u, mem_ticksAt.mpr ⟨(Finset.mem_filter.mp hu).2, congrArg Prod.snd he⟩⟩

private structure PairedVisits {p T t : Nat} (r : StagedVisits p T t)
    (lo mid hi : Nat) (cell : Fin p × Int) where
  prev : Fin t
  next : Fin t
  prev_span : r.cut lo ≤ prev.val ∧ prev.val < r.cut mid
  next_span : r.cut mid ≤ next.val ∧ next.val < r.cut hi
  prev_scan : r.scan prev cell.1 = cell.2
  next_scan : r.scan next cell.1 = cell.2
  consecutive : ∀ u : Fin t, prev < u → u < next → r.scan u cell.1 ≠ cell.2

private theorem PairedVisits.prev_lt_next {p T t lo mid hi : Nat}
    {r : StagedVisits p T t} {cell : Fin p × Int}
    (a : PairedVisits r lo mid hi cell) : a.prev < a.next :=
  show a.prev.val < a.next.val from Nat.lt_of_lt_of_le a.prev_span.2 a.next_span.1

/-- The last visit in the earlier siblings and first visit in the child are
consecutive among all visits to that cell, not merely among sampled visits. -/
private def pairOfOverlap {p T t lo mid hi : Nat} {r : StagedVisits p T t}
    {cell : Fin p × Int} (h₁ : cell ∈ visitedBetween r lo mid)
    (h₂ : cell ∈ visitedBetween r mid hi) : PairedVisits r lo mid hi cell := by
  let as := ticksAt r cell lo mid
  let bs := ticksAt r cell mid hi
  have ha : as.Nonempty := ticksAt_nonempty h₁
  have hb : bs.Nonempty := ticksAt_nonempty h₂
  let x := as.max' ha
  let y := bs.min' hb
  have hx : x ∈ as := Finset.max'_mem _ _
  have hy : y ∈ bs := Finset.min'_mem _ _
  have ⟨hx_span, hx_scan⟩ := mem_ticksAt.mp hx
  have ⟨hy_span, hy_scan⟩ := mem_ticksAt.mp hy
  refine ⟨x,y,hx_span,hy_span,hx_scan,hy_scan,?_⟩
  intro u hxu huy hscan
  have hxu' : x.val < u.val := hxu
  have huy' : u.val < y.val := huy
  by_cases hmid : u.val < r.cut mid
  · have hu : u ∈ as :=
      mem_ticksAt.mpr ⟨⟨hx_span.1.trans hxu'.le, hmid⟩, hscan⟩
    exact (not_lt_of_ge (as.le_max' u hu)) hxu
  · have hu : u ∈ bs :=
      mem_ticksAt.mpr ⟨⟨Nat.le_of_not_gt hmid, huy'.trans hy_span.2⟩, hscan⟩
    exact (not_lt_of_ge (bs.min'_le u hu)) huy

/-- For the same cell and later visit, a consecutive predecessor is unique. -/
private theorem consecutive_predecessor_unique {p T t lo mid hi lo' mid' hi' : Nat}
    {r : StagedVisits p T t} {cell : Fin p × Int}
    (a : PairedVisits r lo mid hi cell) (b : PairedVisits r lo' mid' hi' cell)
    (h : a.next = b.next) : a.prev = b.prev := by
  rcases lt_trichotomy a.prev b.prev with hlt | heq | hgt
  · exact False.elim (a.consecutive b.prev hlt (h.symm ▸ b.prev_lt_next) b.prev_scan)
  · exact heq
  · exact False.elim (b.consecutive a.prev hgt (h ▸ a.prev_lt_next) a.prev_scan)

/-- One ticket for each distinct cell in each earlier-sibling overlap. -/
private abbrev Ticket {p T t : Nat} (r : StagedVisits p T t) (b H n₀ q : Nat) :=
  Σ v : Parent b H, Σ j : Fin b, ↥(siblingOverlap r b H n₀ q v j)

private def ticketVisits {p T t b H n₀ q : Nat} {r : StagedVisits p T t}
    (a : Ticket r b H n₀ q) :
    PairedVisits r (parentStart b H n₀ q a.1)
      (childStart b H n₀ q a.1 a.2.1) (childEnd b H n₀ q a.1 a.2.1)
      a.2.2.val := by
  have ha := a.2.2.property
  change a.2.2.val ∈
    (visitedBetween r (parentStart b H n₀ q a.1) (childStart b H n₀ q a.1 a.2.1) ∩
      visitedBetween r (childStart b H n₀ q a.1 a.2.1) (childEnd b H n₀ q a.1 a.2.1)) at ha
  exact pairOfOverlap (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2

/-- A charge is the later visit, with its physical tape. -/
private def ticketCharge {p T t b H n₀ q : Nat} {r : StagedVisits p T t}
    (a : Ticket r b H n₀ q) : Fin t × Fin p :=
  ((ticketVisits a).next, a.2.2.val.1)

private theorem ticketCharge_injective {p T t b H n₀ q : Nat} {r : StagedVisits p T t}
    (hb : 0 < b) (hn₀ : 0 < n₀) :
    Function.Injective (ticketCharge (r := r) (b := b) (H := H) (n₀ := n₀) (q := q)) := by
  intro a a' h
  obtain ⟨v,j,c,hc⟩ := a
  obtain ⟨v',j',c',hc'⟩ := a'
  let A := ticketVisits (⟨v,j,c,hc⟩ : Ticket r b H n₀ q)
  let B := ticketVisits (⟨v',j',c',hc'⟩ : Ticket r b H n₀ q)
  change (A.next, c.1) = (B.next, c'.1) at h
  have hn : A.next = B.next := congrArg Prod.fst h
  have htape : c.1 = c'.1 := congrArg Prod.snd h
  have hpos : c.2 = c'.2 := calc
    c.2 = r.scan A.next c.1 := A.next_scan.symm
    _ = r.scan B.next c'.1 := by rw [hn, htape]
    _ = c'.2 := B.next_scan
  have hcell : c = c' := Prod.ext htape hpos
  subst c'
  have hp := consecutive_predecessor_unique A B hn
  have hs := radix_straddle_of_ticks r v j A.prev_span A.next_span
  have hs' := radix_straddle_of_ticks r v' j' B.prev_span B.next_span
  rw [← hp, ← hn] at hs'
  obtain ⟨hv,hj⟩ := radix_straddle_unique hb hn₀ hs hs'
  subst v'
  subst j'
  rfl

-- Keep the full-query premise for source fidelity: the injection also works
-- for clipped query ranges, so the proof does not use it. Scope this linter
-- exception to this declaration only.
set_option linter.unusedVariables false in
/-- All earlier-sibling overlaps through the measured final reply require no
more charges than there are visits to physical work-tape cells. -/
theorem global_overlap_charge {p T t b H n₀ q : Nat}
    (r : StagedVisits p T t) (hb : 2 ≤ b) (hn₀ : 0 < n₀)
    (hq : q + b ^ H * n₀ ≤ T) :
    (∑ v : Parent b H, ∑ j : Fin b, (siblingOverlap r b H n₀ q v j).card) ≤ p * t := by
  have hb₀ : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
  have hcard := Fintype.card_le_of_injective
    (ticketCharge (r := r) (b := b) (H := H) (n₀ := n₀) (q := q))
    (ticketCharge_injective hb₀ hn₀)
  simpa only [Ticket, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_fin, Nat.mul_comm t p] using hcard

end TwoTapes.LowerOverlap
