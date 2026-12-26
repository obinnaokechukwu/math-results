module
public import SharpSparseBases.AlgorithmOdometerOrder
import Mathlib.Tactic

/-! Constant physical odometer wire size and exact coordinate capacity
preservation, at every iteration, including the final wrap. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Odometer

def capacities (ds : List Digit) : List ℕ := ds.map fun d=>d.1+d.2

theorem nextDigits_caps (ds : List Digit) : capacities (nextDigits ds).2=capacities ds := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    obtain ⟨r,u⟩:=d
    cases r with
    | zero=>simp [nextDigits,capacities] at ih ⊢;exact ih
    | succ r=>simp [nextDigits,capacities];omega

theorem advance_caps (n : ℕ) (ds : List Digit) : capacities (advance n ds)=capacities ds := by
  induction n generalizing ds with
  | zero=>rfl
  | succ n ih=>rw [advance,ih,nextDigits_caps]

theorem wire_length (ds : List Digit) :
    (wire ds).length=(capacities ds).sum+3*ds.length+1 := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>rw [wire_cons,List.length_append,digitWire_length,ih];simp [capacities];omega

theorem caps_length (ds : List Digit) : (capacities ds).length=ds.length := by simp [capacities]

theorem initialDigits_caps (caps : Degree) : capacities (initialDigits caps)=caps.reverse := by
  simp [capacities,initialDigits,List.map_map,Function.comp_def]

theorem advance_wire_length (n : ℕ) (ds : List Digit) : (wire (advance n ds)).length=(wire ds).length := by
  have hlen := congrArg List.length (advance_caps n ds)
  rw [caps_length,caps_length] at hlen
  rw [wire_length,wire_length,advance_caps,hlen]

theorem initial_wire_length (caps : Degree) :
    (wire (initialDigits caps)).length=caps.sum+3*caps.length+1 := by
  rw [wire_length,initialDigits_caps]
  simp [initialDigits]

theorem trace_caps (n : ℕ) (ds : List Digit) : ∀ t∈trace n ds,capacities t=capacities ds := by
  induction n generalizing ds with
  | zero=>simp [trace]
  | succ n ih=>
    intro t ht
    rw [trace,List.mem_cons] at ht
    rcases ht with rfl|ht
    · rfl
    · exact (ih _ _ ht).trans (nextDigits_caps ds)

theorem currentDegree_bound (ds : List Digit) :
    BoundedDegree (capacities ds).reverse (currentDegree ds) := by
  have h : BoundedDegree (capacities ds) (ds.map Prod.snd) := by
    induction ds with
    | nil=>trivial
    | cons d ds ih=>simp only [capacities,List.map_cons,BoundedDegree];exact ⟨by omega,ih⟩
  have revBound {a b : Degree} (h : BoundedDegree a b) : BoundedDegree a.reverse b.reverse := by
    induction a generalizing b with
    | nil=>cases b <;> simp_all [BoundedDegree]
    | cons c cs ih=>
      cases b with
      | nil=>simp [BoundedDegree] at h
      | cons q qs=>
        have hh:=ih h.2
        have appendBound {a b : Degree} (h : BoundedDegree a b) (c q : ℕ) (hq : q≤c) :
            BoundedDegree (a++[c]) (b++[q]) := by
          induction a generalizing b with
          | nil=>cases b <;> simp_all [BoundedDegree]
          | cons a as ih=>
            cases b with
            | nil=>simp [BoundedDegree] at h
            | cons b bs=>exact ⟨h.1,ih h.2⟩
        simpa [List.reverse_cons] using appendBound hh c q h.1
  exact revBound h

end SharpSparseBases.Algorithm.Binary.Odometer
