module

public import DoubleCriticalV2.Final.DirectConsequences
public import DoubleCritical.PhaseOriginalMarkIndex

/-! Original mark transport for the direct one-cube construction.
The two actual marked bases remain obligations of the direct construction;
this module only pulls their exact marked profiles back to the given graph. -/

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.SpecialForms

universe u v w z l
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z} {α : Type l}
variable [DecidableEq V] [Fintype P] [Fintype α] [DecidableEq α]

theorem direct_marked_original_at
    (D : PhaseData V P B K) (faces : Finset (Finset α)) (G₀ : SimpleGraph α)
    (f : α↪V) (hmarks : D.marks=(Finset.univ : Finset α).map f)
    (hAdj : ∀ x y,D.graph.Adj (f x) (f y) ↔ G₀.Adj x y)
    (hrec : ∀ X : Finset α,D.recognitionCount (X.map f)=faceLoss faces X)
    (k : ℕ)
    (hbase : MarkedCounterexampleAt D.prescribedMarkedGraph
      (fun X => min (D.markedRecognition X+1) (chi (D.prescribedMarkedGraph.induce X))) k) :
    MarkedCounterexampleAt G₀
      (fun X : Set α => min (faceLoss faces X.toFinite.toFinset+1) (chi (G₀.induce X))) k := by
  obtain ⟨e,he,hr⟩ := D.phase_original_mark_index faces G₀ f hmarks hAdj hrec
  obtain ⟨n,F,m,hDC,hn,hχ,hno,hdegree,hminor,hp⟩ := hbase
  have hfinal := marked_min_profile_pullback G₀ D.prescribedMarkedGraph F e he m
    D.markedRecognition (fun X : Set α => faceLoss faces X.toFinite.toFinset) hr hp
  exact ⟨n,F,e.trans m,hDC,hn,hχ,hno,hdegree,hminor,hfinal⟩

theorem direct_marked_original_threshold
    (D : PhaseData V P B K) (faces : Finset (Finset α)) (G₀ : SimpleGraph α)
    (f : α↪V) (hmarks : D.marks=(Finset.univ : Finset α).map f)
    (hAdj : ∀ x y,D.graph.Adj (f x) (f y) ↔ G₀.Adj x y)
    (hrec : ∀ X : Finset α,D.recognitionCount (X.map f)=faceLoss faces X)
    (t n : ℕ) (ht : 0<t) (hn : 0<n)
    (ha : MarkedCounterexampleAt D.prescribedMarkedGraph
      (fun X => min (D.markedRecognition X+1) (chi (D.prescribedMarkedGraph.induce X))) (n*t+1))
    (hb : MarkedCounterexampleAt D.prescribedMarkedGraph
      (fun X => min (D.markedRecognition X+1) (chi (D.prescribedMarkedGraph.induce X))) ((n+1)*t+1)) :
    ∀ k : ℕ,(n*t+1-1)*((n+1)*t+1)≤k →
      MarkedCounterexampleAt G₀
        (fun X : Set α => min (faceLoss faces X.toFinite.toFinset+1) (chi (G₀.induce X))) k := by
  intro k hk
  exact direct_marked_original_at D faces G₀ f hmarks hAdj hrec k
    (direct_marked_threshold D.prescribedMarkedGraph D.markedRecognition t n ht hn ha hb k hk)

end DoubleCritical.V2
