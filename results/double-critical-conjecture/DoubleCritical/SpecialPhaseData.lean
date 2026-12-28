module

public import DoubleCritical.SpecialSetBridge
public import DoubleCritical.RecognitionConditions

/-! # Exact special-set interface to deterministic phase recognition.
The bin packing and witness conditions are inputs to this adapter, not
theorem assumptions that will survive the final construction. It
converts the actual special certificate into PhaseData and supplies
the two-separator and overlap lemmas used by Lemma 5.2. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

namespace SpecialSetCertificate

structure BinPacking (A : SpecialSetCertificate b₀ M C h) (N : Type v) where
  bin : Phases B d → N → Finset (Vertices B d)
  onePerBlock : ∀ π i x y,x∈bin π i → y∈bin π i → x.1=y.1 → x=y
  specialDisjoint : ∀ π i,Disjoint (A.special π) (bin π i)
  binDisjoint : ∀ π i j,i≠j → Disjoint (bin π i) (bin π j)
  covers : ∀ π x,x∈A.special π ∨ ∃ i,x∈bin π i

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

def toPhaseData (Q : BinPacking A N) :
    PhaseData (Vertices B d) (Phases B d) N B where
  block := Prod.fst
  root := Prod.fst
  marks := A.globalMarks
  markedGraph := G.comap Prod.snd
  special := A.special
  bin := Q.bin
  specialRoot := fun π _ hx=>A.special_root π hx
  marksSameBlock := fun _ _ hx hy=>A.global_marks_same_block hx hy
  binAtMostOnePerBlock := Q.onePerBlock
  specialBinDisjoint := Q.specialDisjoint
  binsDisjoint := Q.binDisjoint
  partition := Q.covers
  marksSpecialClique := by
    intro π x y hx hy hxs hys hxy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    have hr : b₀=π.1 := A.special_root π hxs
    have hx' : w∈A.localSet b₀ π.2 := by
      have hh := ((global_membership A.localSet π (tag b₀ w)).mp hxs).2
      change w∈A.localSet π.1 π.2 at hh
      rw [← hr] at hh
      exact hh
    have hy' : z∈A.localSet b₀ π.2 := by
      have hh := ((global_membership A.localSet π (tag b₀ z)).mp hys).2
      change z∈A.localSet π.1 π.2 at hh
      rw [← hr] at hh
      exact hh
    have hn : w≠z := fun he=>hxy (congrArg (tag b₀) he)
    exact hclique _ (A.rootTraceFace π.2) _ (Finset.mem_inter.mpr ⟨hx',hw⟩) _
      (Finset.mem_inter.mpr ⟨hy',hz⟩) hn

variable (Q : BinPacking A N)

omit [Fintype N] [DecidableEq N] in
theorem toPhaseData_recognitionCount (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hx : X⊆M) :
    (A.toPhaseData G hclique Q).recognitionCount (X.map (tag b₀))=faceLoss C X :=
    A.global_special_trace_loss hhered X hx

theorem separate_twice (hd : 4≤d) {x y : Vertices B d} (hne : x≠y) :
    ∃ π ρ : Phases B d,π≠ρ ∧
      x∈A.special π ∧ y∉A.special π ∧ x∈A.special ρ ∧ y∉A.special ρ := by
  classical
  obtain ⟨π,ρ,hπ,hρ,hn⟩ := Finset.one_lt_card_iff.mp (A.special_ordered_pair hd hne)
  exact ⟨π,ρ,hn,(Finset.mem_filter.mp hπ).2.1,(Finset.mem_filter.mp hπ).2.2,
    (Finset.mem_filter.mp hρ).2.1,(Finset.mem_filter.mp hρ).2.2⟩

theorem special_twice (hd : 4≤d) (x : Vertices B d) :
    ∃ π ρ : Phases B d,π≠ρ ∧ x∈A.special π ∧ x∈A.special ρ := by
  let _ : Nontrivial (TernaryWord d) :=
    ⟨⟨fun _=>0,fun _=>1,fun he=>zero_ne_one (congrFun he ⟨0,by omega⟩)⟩⟩
  obtain ⟨y,hy⟩ := exists_ne x.2
  obtain ⟨π,ρ,hn,hπ,_,hρ,_⟩ := A.separate_twice hd (y:=(x.1,y))
    (fun he=>hy (congrArg Prod.snd he).symm)
  exact ⟨π,ρ,hn,hπ,hρ⟩

end SpecialSetCertificate

end DoubleCritical.SpecialForms
