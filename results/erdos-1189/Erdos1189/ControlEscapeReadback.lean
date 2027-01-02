module
public import Erdos1189.ControlPrescription
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- A word escaping the actual table has a genuine test and one
selected prime per bin, with precisely the required alphabet
conditions. This is the existence half of the control construction. -/
theorem control_escape_readback {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (d:I → ℕ) (hQ:∀ a,Fintype.card (Q a)=(l a)^h)
    (hc:∀ a q,∑ v,c a q v=p a q-d a)
    (hp:∀ z,0<constructionAlphabet root s t p z)
    (hb:b≤root) (hs:∀ a v,l a≤s a v) (ht:∀ i,0<t i)
    (hd:∀ a q,d a≤p a q) (hD:∀ j q,D≤p (large j) q)
    (hW:∀ j,W j+1<D)
    (hsmall:∀ a,(∀ j:Fin b,large j≠a) → d a=1)
    (hlarge:∀ j,d (large j)=D)
    (word:Word (constructionAlphabet root s t p))
    (havoid:∀ r:ConstructionControl large root s t l D c W,
      ¬RowHits constructionControlSupport (controlPrescription p d hQ hc hp) r word) :
    ∃ (selected:∀ a,Q a) (test:Fin b),
      (∀ a,(∀ j:Fin b,large j≠a) → (word (.prime a (selected a))).val=0) ∧
      (∀ j≤test,(word (.prime (large j) (selected (large j)))).val≤W j) ∧
      0<(word (.prime (large test) (selected (large test)))).val := by
  classical
  let Coord := ConstructionCoordinate I Q h b
  let Row := ConstructionControl large root s t l D c W
  have hbad (r:Row)
      (hraw:∀ z∈constructionControlSupport r,
        (word z).val=controlRawPrescription p d hQ hc r z) : False := by
    apply havoid r
    intro z hz
    apply Fin.ext
    exact (hraw z hz).trans (constructionRawWord_val _ hp _
      z (controlRawPrescription_bound p d hQ hc hp hb hs ht hd hD hW r z)).symm
  have hroot:(word .root).val<b := by
    by_contra hn
    have hv:((word .root).val)<root:=(word .root).isLt
    let k:Fin (root-b):=⟨(word .root).val-b,by omega⟩
    apply hbad (.inl k)
    intro z hz
    have he:z=(.root:Coord):=Finset.mem_singleton.mp hz
    subst z
    simp only [controlRawPrescription]
    change _=b+((word .root).val-b)
    omega
  let i:Fin b:=⟨(word .root).val,hroot⟩
  have hcode (a:I) (v:Fin h):(word (.code a v)).val<l a := by
    by_contra hn
    have hv:(word (.code a v)).val<s a v:=(word (.code a v)).isLt
    let k:Fin (s a v-l a):=⟨(word (.code a v)).val-l a,by omega⟩
    apply hbad (.inr (.inl ⟨a,v,k⟩))
    intro z hz
    have he:z=(.code a v:Coord):=Finset.mem_singleton.mp hz
    subst z
    simp only [controlRawPrescription]
    change _=l a+((word (.code a v)).val-l a)
    omega
  let cw (a:I) (v:Fin h) : Fin (l a):=⟨(word (.code a v)).val,hcode a v⟩
  let sel:∀ a,Q a:=fun a=>constructionCodeEquiv h (l a) (hQ a) (cw a)
  have hsel (a:I) (v:Fin h):
      ((constructionCodeEquiv h (l a) (hQ a)).symm (sel a) v).val=
        (word (.code a v)).val := by
    change ((constructionCodeEquiv h (l a) (hQ a)).symm
      (constructionCodeEquiv h (l a) (hQ a) (cw a)) v).val=_
    rw [Equiv.symm_apply_apply]
  have hswitch:(word (.switch i)).val=0 := by
    by_contra hn
    have hv:(word (.switch i)).val<t i:=(word (.switch i)).isLt
    let k:Fin (t i-1):=⟨(word (.switch i)).val-1,by omega⟩
    apply hbad (.inr (.inr (.inl ⟨i,k⟩)))
    intro z hz
    rcases Finset.mem_insert.mp hz with hz|hz
    · subst z
      simp only [controlRawPrescription]
      rfl
    · have he:z=(.switch i:Coord):=Finset.mem_singleton.mp hz
      subst z
      simp [controlRawPrescription]
      change _=(word (.switch i)).val-1+1
      omega
  have hrestricted (a:I):(word (.prime a (sel a))).val<d a := by
    by_contra hn
    have hv:(word (.prime a (sel a))).val<p a (sel a):=(word (.prime a (sel a))).isLt
    let idx:Fin (p a (sel a)-d a):=⟨(word (.prime a (sel a))).val-d a,by omega⟩
    let B:=constructionBlockEquiv (c a (sel a)) (hc a (sel a))
    let z:=B.symm idx
    apply hbad (.inr (.inr (.inr (.inl ⟨a,sel a,z.1,z.2⟩))))
    intro y hy
    rcases Finset.mem_insert.mp hy with hy|hy
    · subst y
      simp only [controlRawPrescription]
      exact (hsel a z.1).symm
    · have he:y=(.prime a (sel a):Coord):=Finset.mem_singleton.mp hy
      subst y
      simp [controlRawPrescription]
      change _=d a+(B z).val
      have hB:B z=idx:=B.apply_symm_apply idx
      rw [hB]
      change _=d a+((word (.prime a (sel a))).val-d a)
      omega
  have htest (j:Fin b) (hj:j≤i):
      (word (.prime (large j) (sel (large j)))).val≤W j ∧
      (j=i → 0<(word (.prime (large j) (sel (large j)))).val) := by
    let z:= (word (.prime (large j) (sel (large j)))).val
    have hz:z<D:=by
      have hh:=hrestricted (large j)
      rw [hlarge] at hh
      exact hh
    have hgood:¬(W j<z ∨ (¬j<i ∧ z=0)) := by
      intro hbad'
      obtain ⟨k,hk⟩:=constructionSwitchExcluded_exists (i:=i) (j:=j) (hW j) hz hbad'
      apply hbad (.inr (.inr (.inr (.inr ⟨i,⟨j,hj⟩,sel (large j),k⟩))))
      intro y hy
      rcases Finset.mem_insert.mp hy with hy|hy
      · subst y
        simp [controlRawPrescription,hswitch]
      · have he:y=(.prime (large j) (sel (large j)):Coord):=Finset.mem_singleton.mp hy
        subst y
        simp only [controlRawPrescription]
        exact hk.symm
    refine ⟨Nat.le_of_not_gt (fun h=>hgood (Or.inl h)),?_⟩
    intro he
    apply Nat.pos_of_ne_zero
    intro hzero
    exact hgood (Or.inr ⟨by rw [he]; exact lt_irrefl _,hzero⟩)
  refine ⟨sel,i,?_,fun j hj=>(htest j hj).1,(htest i le_rfl).2 rfl⟩
  intro a ha
  have hh:=hrestricted a
  rw [hsmall a ha] at hh
  omega

end Erdos1189
