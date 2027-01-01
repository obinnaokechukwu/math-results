module

public import DoubleCriticalV2.Final.DirectTargets
public import DoubleCriticalV2.Final.DirectConsequences
public import DoubleCriticalV2.Extension.DirectSimultaneousExtensionWidth
public import DoubleCriticalV2.Extension.CopyLayoutSlices
public import DoubleCriticalV2.Cube.LayoutMultiplicity
import Lean.Elab.Tactic.Omega

/-! The revised direct phase assembly. Choose the actual local
requests in the same root phase graph; build one layout, retain its
width, and transport its exact extension to a constant-family copy join. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open ProductIsolation V2

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]

theorem phase_direct_extension
    (D : PhaseData V P B K) {p s q h : ℕ}
    (H : D.Conditions p s q h) (T : D.RootTypes H) (S : D.Separators H)
    (hs : s=9*p) (hh : 2≤h)
    {N b s0 j : ℕ} (hn : 2*directFreeWidth b j≤N)
    (hb : Fintype.card P+h*(Fintype.card P+h+1)≤b)
    (hL : Fintype.card V+h≤s0) (hcap : s0*(b+4)≤2^j)
    (hcount : Fintype.card
      (DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition N)<
        2^(N-2*directFreeWidth b j)) (i₀ : Fin N) :
    ∃ (A : Type u) (_ : Fintype A) (Nb : A→Set (Fin N×V)),
      IsExtension (copyJoin D.graph) Nb ∧
      IsDoubleCritical (extensionGraph (copyJoin D.graph) Nb) ∧
      (∀ a : A,∃ a' : A,a≠a') ∧
      (∀ Z : Set D.marks,D.markedRecognition Z<chi (D.prescribedMarkedGraph.induce Z) →
        loss (extensionGraph (copyJoin D.graph) Nb)
          (extensionMark (A:=A) (copyMark i₀ (⟨Subtype.val,Subtype.val_injective⟩ :
            D.marks↪V)) '' Z)=D.markedRecognition Z+1) ∧
      (∀ a : A,∃ i : Fin N,∀ k : Fin N,k≠i→18*p≤(addedNeighborSlice Nb a k).card) := by
  classical
  let Q := DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition N
  let e : D.marks↪V := ⟨Subtype.val,Subtype.val_injective⟩
  let factor : Q→Fin N :=
    directTargetFactor D.graph D.prescribedMarkedGraph D.markedRecognition i₀
  let X : Q→Set V := directLocalTarget D.graph D.prescribedMarkedGraph D.markedRecognition e
  let Y (a : Q) : Finset V := D.directLocalFinset a
  have each (a : Q) := D.direct_target_requests H T S hs hh a
  let ρ (a : Q) : P := Classical.choose (each a)
  let J (a : Q) := D.ObstructionIndices (ρ a) (Y a)
  let L (a : Q) := D.Labels (ρ a) (Y a)
  let blocks (a : Q) : J a→Finset (L a) := D.indexedObstruction (ρ a) (Y a)
  let allowed (a : Q) : L a→Set V := D.allowedSet (ρ a) (Y a)
  let β := D.rootVertexType H T
  have hReq (a : Q) : RequestConditions D.graph (X a) (blocks a) (allowed a) := by
    change RequestConditions D.graph
      (directLocalTarget D.graph D.prescribedMarkedGraph D.markedRecognition e a) _ _
    rw [←D.direct_local_finset_coe a]
    exact (Classical.choose_spec (each a)).1
  have hJ (a : Q) : Fintype.card (J a)≤b :=
    (Classical.choose_spec (each a)).2.2.trans hb
  have hsize (a : Q) (g : J a) : (blocks a g).card≤s0 :=
    (Finset.card_le_univ _).trans ((Classical.choose_spec (each a)).2.1.trans hL)
  have hR : 0<directFreeWidth b j := by unfold directFreeWidth; omega
  have hN : 0<N := by omega
  obtain ⟨Lyt,hwidth,hExt,_hchi,hGain,hDCall⟩ :=
    direct_simultaneous_extension_theorem_with_width
      (fun _ : Fin N => D.graph) (Function.Embedding.refl (Fin N)) (fun _ => β)
      factor X blocks allowed b s0 j
      (fun _ => D.vertexCritical_of_root_conditions H T S hs)
      (fun _ => D.bitProperty_of_root_conditions H T S hs)
      hReq hJ hsize hcap hn hcount
  have hDC := hDCall (by
    intro i x y ha hl
    let a : Q := Sum.inl (i,⟨(x,y),ha,hl⟩)
    refine ⟨a,?_⟩
    change (fun z : V => (⟨i,z⟩ : Σ _ : Fin N,V)) '' ({x,y}:Set V) =
      {⟨i,x⟩,⟨i,y⟩}
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      rcases Set.mem_insert_iff.mp hv with hv|hv
      · subst v
        simp
      · have hv' : v=y := Set.mem_singleton_iff.mp hv
        subst v
        simp
    · intro hz
      rcases Set.mem_insert_iff.mp hz with hz|hz
      · subst z
        exact ⟨x,by simp,rfl⟩
      · have hz' : z=⟨i,y⟩ := Set.mem_singleton_iff.mp hz
        subst z
        exact ⟨y,by simp,rfl⟩)
  let _ : Finite Lyt.Occurrence := Lyt.occurrence_finite
  let enum : Fintype Lyt.Occurrence := Fintype.ofFinite _
  let Nb := transportNeighborhood (sigmaCopyJoinIso (I:=Fin N) D.graph)
    (Lyt.neighborhood (Function.Embedding.refl (Fin N)) factor allowed (fun _ => β))
  obtain ⟨hE,hDC',hGain'⟩ := same_copy_extension_certificate
    D.graph _ factor X hExt hDC hGain
  have hwidth' (a : Q) : (Lyt.directions a).card<N := by
    have he := hwidth a
    change (Lyt.directions a).card=directFreeWidth b j at he
    omega
  have hJ' (a : Q) : Nonempty (J a) := by
    obtain ⟨C⟩ := colorable_chi D.graph
    obtain ⟨g,_⟩ := (hReq a).obstruction C
    exact ⟨g⟩
  refine ⟨Lyt.Occurrence,enum,Nb,hE,hDC',
    Lyt.occurrence_has_other hN hwidth' hJ',?_,?_⟩
  · intro Z hstrict
    let a : Q := Sum.inr ⟨Z,hstrict⟩
    have hg := hGain' a
    change loss (extensionGraph (copyJoin D.graph) Nb)
      (joinVertexSet ((fun x : V => (i₀,x)) '' (e '' Z)) (∅:Set Lyt.Occurrence)) =
        loss D.graph (e '' Z)+1 at hg
    rw [(D.phase_marked_profile H hs).2 Z] at hg
    rw [extensionMark_image,copyMark_image]
    exact hg
  · intro a
    refine Lyt.same_copy_neighbor_slices_except D.graph factor allowed β hN (18*p) ?_ a
    intro i
    have hi := D.root_type_vertices_card_ge H T i
    have he : 18*p=2*s := by omega
    change 18*p ≤ ((Finset.univ : Finset V).filter
      (fun x => D.rootVertexType H T x=i)).card
    rw [he]
    exact hi

end DoubleCritical.PhaseData
