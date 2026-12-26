module
public import SharpSparseBases.AlgorithmMachineCoeffLoop
import Mathlib.Tactic

/-! # Exact prepared-stream specification for the existing coefficient step.
The actual functional first-match association-list lookup determines
each valid address. Zero/out-of-range terms are omitted. The subsequent
physical loop executes all nonzero-address summands. Building this
prepared stream from the raw exponent table is a separate machine stage. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoop

structure Split where
  pre : CoeffTable
  value : ℕ
  post : CoeffTable

def splitTable (q : Degree) : CoeffTable→Option Split
  | []=>none
  | (x,v)::xs=>
    if x=q then some ⟨[],v,xs⟩ else
      (splitTable q xs).map fun t=>{t with pre:=(x,v)::t.pre}

theorem splitTable_some (q : Degree) (prev : CoeffTable) (s : Split)
    (h : splitTable q prev=some s) :
    prev=s.pre++(q,s.value)::s.post ∧ lookup prev q=s.value := by
  induction prev generalizing s with
  | nil=>simp [splitTable] at h
  | cons p ps ih=>
    obtain ⟨x,v⟩:=p
    rw [splitTable] at h
    by_cases hx : x=q
    · simp [hx] at h
      subst s
      simp [hx,lookup]
    · rw [ite_eq_right hx] at h
      cases hsp : splitTable q ps with
      | none=>simp [hsp] at h
      | some t=>
        simp [hsp] at h
        subst s
        obtain ⟨he,hl⟩:=ih t hsp
        refine ⟨?_,?_⟩
        · change (x,v)::ps=(x,v)::(t.pre++(q,t.value)::t.post)
          rw [he]
        · simpa [lookup,hx] using hl

theorem splitTable_none (q : Degree) (prev : CoeffTable) (h : splitTable q prev=none) :
    lookup prev q=0 := by
  induction prev with
  | nil=>rfl
  | cons m ms ih=>
    obtain ⟨x,v⟩:=m
    rw [splitTable] at h
    by_cases hx : x=q
    · simp [hx] at h
    · simp [hx] at h
      simpa [lookup,hx] using ih h

def makeSpec (w : ℕ) (prev : CoeffTable) (q : Degree) (m : Monomial) : Option TermSpec :=
  (subtractDegree q m.1).bind fun z=>
    (splitTable z prev).map fun s=>⟨encodeRow w s.pre,encodeRow w s.post,m.2,s.value⟩

def makeSpecs (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) : List TermSpec :=
  f.filterMap (makeSpec w prev q)

theorem makeSpecs_sum (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) :
    termSum (makeSpecs w prev q f)=
      (f.map fun (e,c)=>match subtractDegree q e with
        | none=>0 | some z=>c*lookup prev z).sum := by
  induction f with
  | nil=>rfl
  | cons m ms ih=>
    obtain ⟨e,c⟩:=m
    change termSum (( (e,c)::ms).filterMap (makeSpec w prev q)) =
      (match subtractDegree q e with | none=>0 | some z=>c*lookup prev z) + _
    simp only [List.filterMap_cons]
    cases h : subtractDegree q e with
    | none=>
      have he : makeSpec w prev q (e,c)=none := by simp [makeSpec,h]
      rw [he]
      simpa [makeSpecs,List.sum_eq_foldr] using ih
    | some z=>
      cases hs : splitTable z prev with
      | none=>
        have hh:=splitTable_none z prev hs
        have he : makeSpec w prev q (e,c)=none := by simp [makeSpec,h,hs]
        rw [he]
        simpa [makeSpecs,hh,List.sum_eq_foldr] using ih
      | some s=>
        have hh:=(splitTable_some z prev s hs).2
        have he : makeSpec w prev q (e,c)=some
            ⟨encodeRow w s.pre,encodeRow w s.post,c,s.value⟩ := by simp [makeSpec,h,hs]
        rw [he]
        change c*s.value+termSum (makeSpecs w prev q ms)=c*lookup prev z+_
        rw [hh,ih]
        simp [List.sum_eq_foldr]


theorem makeSpecs_valid (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor)
    (hc : ∀ m∈f,m.2<2^w) (hp : ∀ p∈prev,p.2<2^w) :
    ∀ s∈makeSpecs w prev q f,s.Valid w (encodeRow w prev) := by
  intro s hs
  obtain ⟨m,hm,h⟩:=List.mem_filterMap.mp hs
  unfold makeSpec at h
  cases hz : subtractDegree q m.1 with
  | none=>simp [hz] at h
  | some z=>
    cases hsp : splitTable z prev with
    | none=>simp [hz,hsp] at h
    | some t=>
      simp [hz,hsp] at h
      subst s
      obtain ⟨he,_⟩:=splitTable_some z prev t hsp
      refine ⟨?_,hc m hm,?_⟩
      · rw [he]
        simp [encodeRow,List.flatMap_append,List.append_assoc]
      · apply hp (z,t.value)
        rw [he]
        simp

theorem coeffStep_prepared_execution (w : ℕ) (prev : CoeffTable) (caps q : Degree) (f : Factor)
    (hQ : BoundedDegree caps q) (hc : ∀ m∈f,m.2<2^w) (hp : ∀ p∈prev,p.2<2^w)
    (hfit : lookup (coeffStep caps f prev) q<2^w) :
    let qs:=makeSpecs w prev q f
    ∃ n≤qs.length*(3*(encodeRow w prev).length+20*w^2+35*w+27)+3,
      ConditionalTM2.Ticks (Turing.TM2.step machine) n
        (input w 0 (encodeRow w prev) qs)
        (output (encodeRow w prev) w (lookup (coeffStep caps f prev) q)) := by
  intro qs
  have he : lookup (coeffStep caps f prev) q=termSum qs := by
    unfold coeffStep
    rw [lookup_mapped _ ((mem_degrees caps q).mpr hQ),makeSpecs_sum]
    rfl
  have hfit' : 0+termSum qs<2^w := by rw [←he,zero_add];exact hfit
  obtain ⟨n,hn,ht⟩:=full_prepared_loop w 0 (encodeRow w prev) qs
    (makeSpecs_valid w prev q f hc hp) hfit'
  exact ⟨n,hn,by simpa [←he] using ht⟩

end SharpSparseBases.Algorithm.Binary.CoeffLoop
