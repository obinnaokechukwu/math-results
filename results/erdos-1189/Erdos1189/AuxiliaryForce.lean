module
public import Erdos1189.AuxiliaryEscape

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ρ] in
/-- A constant digit on complete auxiliary escapes forces every ending row
of its group to be present and to agree at every earlier inspected digit. -/
theorem auxiliary_constant_forces {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (A : AuxiliarySchedule p support m) (hp : ∀ i,2≤p i)
    (T : Finset ρ) (a : ρ → Word p) (j : Fin m) (w0 : Word p)
    (hConst : ∀ w, AuxiliaryEscapes A T a m w → w (A.digit j)=w0 (A.digit j))
    (w : Word p) (hw : AuxiliaryEscapes A T a m w) :
    ∀ r∈A.rows j, r∈T ∧ ∀ x∈support r, x≠A.digit j → w x=a r x := by
  classical
  let i := A.digit j
  let Z : Finset (Fin (p i)) := Finset.univ.erase (w i)
  have hEach : ∀ z : Z, ∃ r : ↥(A.rows j), r.val ∈ T ∧
      RowHits support a r.val (Function.update w i z.val) := by
    intro z
    let v : Word p := Function.update w i z.val
    have hz : z.val ≠ w i := (Finset.mem_erase.mp z.property).1
    have hno : ¬ AuxiliaryEscapes A T a (j.val+1) v := by
      intro hv
      obtain ⟨u,hu,hagree⟩ := auxiliary_escape_extend A hp T a (j.val+1) (by omega) v hv
      have h1 := hagree j (by omega)
      have h2 := (hConst u hu).trans (hConst w hw).symm
      exact hz (by simpa [v,i] using h1.symm.trans h2)
    unfold AuxiliaryEscapes at hno
    push Not at hno
    obtain ⟨k,hk,r,hr,hrT,hh⟩ := hno
    have hkj : k=j := by
      by_contra hne
      have hlt : k.val < j.val := by have hv : k.val≠j.val := fun h => hne (Fin.ext h); omega
      apply hw k k.isLt r hr hrT
      intro x hx
      obtain ⟨l,hl,rfl⟩ := A.earlier k r hr x hx
      have hli : A.digit l ≠ i := fun e => (Nat.ne_of_lt (lt_of_le_of_lt hl hlt))
        (congrArg Fin.val (A.injective e))
      simpa only [v,Function.update_of_ne hli] using hh _ hx
    subst k
    exact ⟨⟨r,hr⟩,hrT,hh⟩
  choose f hfT hfHit using hEach
  have hf : Function.Injective f := by
    intro z z' he
    have h1 := hfHit z i (A.last_mem j _ (f z).property)
    have h2 := hfHit z' i (A.last_mem j _ (f z').property)
    simp only [Function.update_self] at h1 h2
    rw [he] at h1
    exact Subtype.ext (h1.trans h2.symm)
  have hCard : Fintype.card ↥Z = Fintype.card ↥(A.rows j) := by
    simp [Z,A.card_rows,i]
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hCard⟩).2
  intro r hr
  obtain ⟨z,hz⟩ := hsur ⟨r,hr⟩
  have hT := hfT z
  have hHit := hfHit z
  rw [hz] at hT hHit
  refine ⟨hT,fun x hx hxi => ?_⟩
  have hxi' : x ≠ i := hxi
  simpa only [Function.update_of_ne hxi'] using hHit x hx

end Erdos1189
