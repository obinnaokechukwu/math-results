module
public import Erdos1189.LocalHall
public import Erdos1189.ForcedMatching

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ρ] in
private theorem escape_incident_iff (support : ρ → Finset ι) (R : Finset ρ)
    (V : Finset ι) (r : ρ) : r ∈ incidentRows support R V ↔
    r ∈ R ∧ ∃ i ∈ V, i ∈ support r := by
  classical
  simp only [incidentRows,Finset.mem_filter,Finset.disjoint_left]
  constructor
  · rintro ⟨hr,h⟩
    push Not at h
    obtain ⟨i,hi,hV⟩ := h
    exact ⟨hr,i,hV,hi⟩
  · rintro ⟨hr,i,hi,his⟩
    exact ⟨hr,fun hd => hd his hi⟩

private theorem erase_two_lower (R : Finset ρ) (r s : ρ) :
    R.card ≤ ((R.erase r).erase s).card + 2 := by
  have h (A : Finset ρ) (x : ρ) : A.card ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · rw [Finset.card_erase_of_mem hx]
      omega
    · simp [Finset.erase_eq_of_notMem hx]
  have h1 := h R r
  have h2 := h (R.erase r) s
  omega

/-- Equality sets cannot be inclusion-minimal unless they consist of one digit. -/
theorem local_equality_singleton (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hi : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U ⊆ usedDigits support R)
    (heq : (incidentRows support R U).card = 1 + digitCost p U)
    (hmin : ∀ V : Finset ι, V ⊂ U → V.Nonempty →
      (incidentRows support R V).card ≠ 1 + digitCost p V) :
    ∃ i, U = {i} := by
  classical
  obtain ⟨a,ha⟩ := hi.1
  obtain ⟨i,hiU⟩ := hU
  by_contra hbad
  let N := incidentRows support R U
  let M := incidentRows support R {i}
  have hMU : M ⊆ N := by
    intro r hr
    obtain ⟨hrR,j,hj,hjs⟩ := (escape_incident_iff support R {i} r).mp hr
    have hj' := Finset.mem_singleton.mp hj
    exact (escape_incident_iff support R U r).mpr ⟨hrR,i,hiU,hj' ▸ hjs⟩
  have hMS : ∀ r ∈ M, i ∈ support r := by
    intro r hr
    obtain ⟨_,j,hj,hjs⟩ := (escape_incident_iff support R {i} r).mp hr
    exact Finset.mem_singleton.mp hj ▸ hjs
  have hinj : Function.Injective (fun r : M => a r.val i) := by
    intro r s hsame
    by_contra hne
    have hrs : r.val ≠ s.val := fun h => hne (Subtype.ext h)
    let C := digitCopies p U
    let c : DigitCopy p := ⟨i,⟨0,by have := hp i; omega⟩⟩
    let T := N.erase r.val
    have hc : c ∈ C := (digitCopies_mem p U c).mpr hiU
    have hrN : r.val ∈ N := hMU r.property
    have hsN : s.val ∈ N := hMU s.property
    have hsT : s.val ∈ T := Finset.mem_erase.mpr ⟨Ne.symm hrs,hsN⟩
    have hCT : C.card = T.card := by
      rw [digitCopies_card,Finset.card_erase_of_mem hrN]
      change N.card = 1 + digitCost p U at heq
      omega
    have hHall : ∀ A ⊆ C.erase c, A.card ≤ ((T.erase s.val).filter
        fun x => ∃ y ∈ A, y.1 ∈ support x).card := by
      intro A hA
      by_cases hAe : A = ∅
      · simp [hAe]
      let V := A.image Sigma.fst
      have hVU : V ⊆ U := by
        intro j hj
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
        exact (digitCopies_mem p U y).mp (Finset.mem_erase.mp (hA hy)).2
      have hVne : V.Nonempty := (Finset.ne_empty_iff_nonempty.mp hAe).image _
      have hAc : A.card ≤ digitCost p V := by
        rw [← digitCopies_card]
        exact Finset.card_le_card fun y hy => (digitCopies_mem p V y).mpr (Finset.mem_image_of_mem _ hy)
      have hFilter : (T.erase s.val).filter (fun x => ∃ y ∈ A, y.1 ∈ support x) =
          ((incidentRows support R V).erase r.val).erase s.val := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_erase,T]
        constructor
        · rintro ⟨⟨hs,hr,hx⟩,y,hy,hys⟩
          have hxR := ((escape_incident_iff support R U x).mp hx).1
          exact ⟨hs,hr,(escape_incident_iff support R V x).mpr
            ⟨hxR,y.1,Finset.mem_image_of_mem _ hy,hys⟩⟩
        · rintro ⟨hs,hr,hx⟩
          obtain ⟨hxR,j,hj,hjs⟩ := (escape_incident_iff support R V x).mp hx
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
          exact ⟨⟨hs,hr,(escape_incident_iff support R U x).mpr ⟨hxR,y.1,hVU (Finset.mem_image_of_mem _ hy),hjs⟩⟩,y,hy,hjs⟩
      rw [hFilter]
      by_cases hV : V = U
      · rw [hV]
        have hA' := Finset.card_le_card hA
        rw [Finset.card_erase_of_mem hc] at hA'
        have hT' := Finset.card_erase_of_mem hsT
        change ((N.erase r.val).erase s.val).card = T.card - 1 at hT'
        change A.card ≤ ((N.erase r.val).erase s.val).card
        omega
      · have hVlt : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hVU,hV⟩
        have hLower := local_hall p hp support R hi V hVne (hVU.trans hused)
        have hStrict := hmin V hVlt hVne
        have hErase := erase_two_lower (incidentRows support R V) r.val s.val
        omega
    obtain ⟨f,hf,hm,hb⟩ := finiteHall_forced C T c s.val hc hsT hCT
      (fun y x => y.1 ∈ support x) (hMS _ s.property) hHall
    obtain ⟨w,hw⟩ := matched_escape p hp T a f hf
    obtain ⟨x,hx,hHit⟩ := incident_projection_cover p support R hi a ha U ⟨i,hiU⟩ hused w
    by_cases hxr : x = r.val
    · subst x
      have hnot := hw ⟨s.val,hsT⟩
      rw [hb] at hnot
      exact hnot ((hHit i (hMS r.val r.property) hiU).trans hsame)
    · let y : T := ⟨x,Finset.mem_erase.mpr ⟨hxr,hx⟩⟩
      exact hw y (hHit _ (hm y).2 ((digitCopies_mem p U _).mp (hm y).1))
  have hCard := Fintype.card_le_of_injective (fun r : M => a r.val i) hinj
  rw [Fintype.card_coe,Fintype.card_fin] at hCard
  have hSingle : ({i} : Finset ι) ⊆ U := Finset.singleton_subset_iff.mpr hiU
  have hProper : ({i} : Finset ι) ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hSingle,fun h => hbad ⟨i,h.symm⟩⟩
  have hLower := local_hall p hp support R hi {i} (Finset.singleton_nonempty i) (hSingle.trans hused)
  have hStrict := hmin {i} hProper (Finset.singleton_nonempty i)
  change 1 + digitCost p {i} ≤ M.card at hLower
  change M.card ≠ 1 + digitCost p {i} at hStrict
  simp only [digitCost,Finset.sum_singleton] at hLower hStrict
  have := hp i
  omega

end Erdos1189
