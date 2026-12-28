module

public import DoubleCritical.ProductIsolation

/-! The exact private-product lemma of §4, before graph realization.
A word isolates one specified valid product of a chosen transversal,
not merely one label class. Every permitted value of one specified bit
can be imposed. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

theorem active_product_ext {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    {S : ReportSystem L b ell width} {p q : Product b width}
    {w : ∀ g, Word (width g)}
    (hp : Valid S p) (hq : Valid S q) (ap : Active p w) (aq : Active q w)
    (hg : q.group=p.group) (hf : q.factors=p.factors) : q=p := by
  cases p with
  | mk pg px pf =>
    cases q with
    | mk qg qx qf =>
      change qg=pg at hg
      subst qg
      change qf=pf at hf
      subst qf
      have ep := active_point hp ap
      have eq := active_point hq aq
      change w pg=px at ep
      change w pg=qx at eq
      have ee : qx=px := eq.symm.trans ep
      exact congrArg (fun z : Word (width pg) => (⟨pg,z,pf⟩ : Product b width)) ee

/-- Word selection with a single prescribed bit, serving the transversal
at every group, and uniqueness among all valid active products with the
same label. Different reporting points and different choices of factors
are both excluded. -/
theorem isolate_product {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    (p : Product b width) (hv : Valid S p) (D : Set L)
    (hD : ∀ h : Fin b, ∃ l∈S.blocks h, l∈D)
    (hl : label S p∈D)
    (g₀ : Fin b) (k₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (p.factors g₀) k₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      Active p w ∧ (∀ g, (S.report g (w g)).1∈D) ∧
      (∀ q : Product b width, Valid S q → Active q w → label S q=label S p → q=p) ∧
      w g₀ k₀=v₀ := by
  classical
  let l := label S p
  let i := index S p
  let Good : ∀ g, Word (width g) → Prop := fun h x =>
    Matches (p.factors h) x ∧
      (h≠p.group → l∈S.blocks h →
        S.report h x=(l,cyclicPred i) ∧
          PrivateIn (S.cover h l i) (p.factors h) x) ∧
      (h≠p.group → l∉S.blocks h → (S.report h x).1∈D)
  have each : ∀ (g : Fin b) (k : Fin (width g)) (v : Bool),
      Permits (p.factors g) k v → ∃ w, Good g w ∧ w k=v := by
    intro g k v hvbit
    by_cases eq : g=p.group
    · subst g
      rw [hv.1] at hvbit
      refine ⟨p.point,⟨?_,fun h => (h rfl).elim,fun h => (h rfl).elim⟩,
        permitted_point_eq _ _ _ hvbit⟩
      rw [hv.1]
      exact (matches_point_iff _ _).2 rfl
    · by_cases hm : l∈S.blocks g
      · obtain ⟨w,hw,hbit,hpriv⟩ :=
          S.private_point g l hm i (p.factors g) (hv.2.1 g eq hm) k v hvbit
        exact ⟨w,⟨hpriv.1,fun _ _ => ⟨hw,hpriv⟩,fun _ hn => (hn hm).elim⟩,hbit⟩
      · obtain ⟨x,hx,hxd⟩ := hD g
        obtain ⟨w,hw,hbit⟩ := S.fixedBit g x hx i k v
        refine ⟨w,⟨?_,fun _ hn => (hm hn).elim,fun _ _ => ?_⟩,hbit⟩
        · rw [hv.2.2 g eq hm]
          exact matches_free _
        · simpa [hw] using hxd
  obtain ⟨w,hgood,hbit⟩ :=
    choose_product_with_bit S.positive p.factors Good each g₀ k₀ v₀ allowed
  have ha : Active p w := fun g => (hgood g).1
  have hpoint := active_point hv ha
  let reports := fun g => S.report g (w g)
  have hrp : reports p.group=(l,i) := by
    change S.report p.group (w p.group)=(l,i)
    rw [hpoint]
    rfl
  have hcomp : ∀ g, g≠p.group → (reports g).1=l → reports g=(l,cyclicPred i) := by
    intro g hne hlabel
    have hm : l∈S.blocks g := by
      rw [←hlabel]
      exact S.sound g (w g)
    exact ((hgood g).2.1 hne hm).1
  have hlabels : ∀ g, (reports g).1∈D := by
    intro g
    by_cases eq : g=p.group
    · subst g
      simpa [hrp] using hl
    · by_cases hm : l∈S.blocks g
      · have hr := ((hgood g).2.1 eq hm).1
        change (S.report g (w g)).1∈D
        simpa [hr] using hl
      · exact (hgood g).2.2 eq hm
  have hir := isolated_index reports he p.group l i hrp hcomp
  refine ⟨w,ha,hlabels,?_,hbit⟩
  intro q hq aq hlq
  have hqp := active_point hq aq
  have hlabelq : (reports q.group).1=l := by
    change (S.report q.group (w q.group)).1=l
    rw [hqp]
    exact hlq
  have hkg := active_kept S he hq aq
  have hg : q.group=p.group := by
    by_contra hn
    exact (hir.2 q.group hn hlabelq) hkg
  have hiq : index S q=i := by
    unfold index
    rw [←hqp,hg,hpoint]
    rfl
  have hfac : q.factors=p.factors := by
    funext h
    by_cases hh : h=p.group
    · subst h
      have fq : q.factors q.group=pointBox (w q.group) := by
        rw [hqp]
        exact hq.1
      have fp : p.factors p.group=pointBox (w p.group) := by
        rw [hpoint]
        exact hv.1
      rw [hg] at fq
      exact fq.trans fp.symm
    · have hhq : h≠q.group := by simpa [hg] using hh
      by_cases hm : l∈S.blocks h
      · have hmq : label S q∈S.blocks h := by simpa [hlq] using hm
        have mq := hq.2.1 h hhq hmq
        have mq' : q.factors h ∈ S.cover h l i := by simpa [hlq,hiq] using mq
        have priv := ((hgood h).2.1 hh hm).2
        by_contra hn
        exact (priv.2 (q.factors h) mq' hn) (aq h)
      · have hmq : label S q∉S.blocks h := by simpa [hlq] using hm
        exact (hq.2.2 h hhq hmq).trans (hv.2.2 h hh hm).symm
  exact active_product_ext hv hq ha aq hg hfac

end DoubleCritical.ProductIsolation
