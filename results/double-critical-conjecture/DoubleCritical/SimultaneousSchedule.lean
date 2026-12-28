module

public import DoubleCritical.SimultaneousCriticality

/-! # Actual greedy target-line and point-cell partition for Lemma 2.2.
Reserve one line for every pair (copy coordinate, target index), even
when directions repeat. After greedy reservation, the rest of the cube
forms singleton cells. The added type at a line is its actual supplied
target extension; a singleton cell has exactly one added vertex. -/

@[expose] public section

namespace DoubleCritical.Cube

universe u v w
variable {n : ℕ}
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (dir : I→Fin n)

theorem reserve_finite_requests
    (hbound : 2*Fintype.card I<2^(n-1)) :
    ∃ f : I→Word n,∀ s t,s≠t → Disjoint (line (dir s) (f s)) (line (dir t) (f t)) := by
  classical
  have aux (S : Finset I) (hS : 2*S.card<2^(n-1)) :
      ∃ f : I→Word n,∀ s∈S,∀ t∈S,s≠t → Disjoint (line (dir s) (f s)) (line (dir t) (f t)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _=>false,by simp⟩
    | @insert i S hi ih =>
      have hs : 2*S.card<2^(n-1) := by rw [Finset.card_insert_of_notMem hi] at hS; omega
      obtain ⟨f,hf⟩ := ih hs
      let old : List (LineSpec n) := S.toList.map (fun t=>(dir t,f t))
      have hold : 2*old.length<2^(n-1) := by simpa [old] using hs
      obtain ⟨x,hx⟩ := exists_fresh_line (dir i) old hold
      let g : I→Word n := fun t=>if t=i then x else f t
      have hgi : g i = x := by unfold g; exact ite_eq_left rfl
      have hgOld (t : I) (hti : t≠i) : g t = f t := by unfold g; exact ite_eq_right hti
      refine ⟨g,?_⟩
      intro s hss t htt hne
      rcases Finset.mem_insert.mp hss with hsi|hs
      · subst s
        rcases Finset.mem_insert.mp htt with hti|ht
        · exact (hne hti.symm).elim
        · have hti : t≠i := fun he=>hi (he ▸ ht)
          have hmem : (dir t,f t)∈old := List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩
          rw [hgi,hgOld t hti]
          exact hx (dir t,f t) hmem
      · rcases Finset.mem_insert.mp htt with hti|ht
        · subst t
          have hsi : s≠i := fun he=>hi (he ▸ hs)
          have hmem : (dir s,f s)∈old := List.mem_map.mpr ⟨s,Finset.mem_toList.mpr hs,rfl⟩
          rw [hgOld s hsi,hgi]
          exact lineDisjoint_symm (s:=(dir i,x)) (t:=(dir s,f s)) (hx (dir s,f s) hmem)
        · have hsi : s≠i := fun he=>hi (he ▸ hs)
          have hti : t≠i := fun he=>hi (he ▸ ht)
          rw [hgOld s hsi,hgOld t hti]
          exact hf s hs t ht hne
  obtain ⟨f,hf⟩ := aux Finset.univ (by simpa using hbound)
  exact ⟨f,fun s t hne=>hf s (Finset.mem_univ _) t (Finset.mem_univ _) hne⟩

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

structure TargetSchedule (Q : Type u) (n : ℕ) where
  lineWord : Fin n×Q→Word n
  linesDisjoint : ∀ a b,a≠b → Disjoint (line a.1 (lineWord a)) (line b.1 (lineWord b))

theorem target_schedule_exists (n : ℕ) (hbound : 2*n*Fintype.card Q<2^(n-1)) :
    Nonempty (TargetSchedule Q n) := by
  have hc : 2*Fintype.card (Fin n×Q)<2^(n-1) := by
    rw [Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]; exact hbound
  obtain ⟨f,hf⟩ := reserve_finite_requests (n:=n) (dir:=Prod.fst) hc
  exact ⟨⟨f,hf⟩⟩

namespace TargetSchedule

variable (S : TargetSchedule Q n)

def outside (x : Word n) : Prop := ∀ a,¬Matches (line a.1 (S.lineWord a)) x

abbrev CellIndex (S : TargetSchedule Q n) := (Fin n×Q)⊕{x : Word n // S.outside x}

noncomputable instance : Fintype (CellIndex S) := by
  classical
  unfold CellIndex
  have : Fintype (Word n) := by unfold Word; infer_instance
  have : Fintype {x : Word n // S.outside x} := Fintype.ofFinite _
  exact Fintype.ofFinite _
noncomputable instance : DecidableEq (CellIndex S) := Classical.decEq _

def scheduledCell (c : CellIndex S) : Cell n :=
    match c with
    | Sum.inl a=>line a.1 (S.lineWord a)
    | Sum.inr x=>point x.val

omit [DecidableEq Q] in
theorem scheduled_cover (x : Word n) : ∃ c : CellIndex S,Matches (S.scheduledCell c) x := by
  classical
  by_cases he : ∃ a,Matches (line a.1 (S.lineWord a)) x
  · obtain ⟨a,ha⟩ := he; exact ⟨Sum.inl a,ha⟩
  · exact ⟨Sum.inr ⟨x,fun a h=>he ⟨a,h⟩⟩,(matches_point_iff x x).mpr rfl⟩

omit [Fintype Q] [DecidableEq Q] in
theorem scheduled_disjoint (c e : CellIndex S) (hne : c≠e) :
    Disjoint (S.scheduledCell c) (S.scheduledCell e) := by
  rcases c with a|x <;> rcases e with b|y
  · exact S.linesDisjoint a b (fun he=>hne (congrArg Sum.inl he))
  · rintro ⟨z,hz,hy⟩
    have he := (matches_point_iff y.val z).mp hy
    exact y.property a (he ▸ hz)
  · rintro ⟨z,hx,hz⟩
    have he := (matches_point_iff x.val z).mp hx
    exact x.property b (he ▸ hz)
  · rintro ⟨z,hx,hy⟩
    have he : x=y := Subtype.ext (((matches_point_iff x.val z).mp hx).symm.trans ((matches_point_iff y.val z).mp hy))
    exact hne (congrArg Sum.inr he)

omit [Fintype Q] [DecidableEq Q] in
theorem scheduled_vary_one (c : CellIndex S) (i j : Fin n)
    (hi : S.scheduledCell c i=none) (hj : S.scheduledCell c j=none) : i=j := by
  cases c with
  | inl a =>
    change line a.1 (S.lineWord a) i=none at hi
    change line a.1 (S.lineWord a) j=none at hj
    by_cases hii:i=a.1
    · by_cases hjj:j=a.1
      · exact hii.trans hjj.symm
      · simp [line,hjj] at hj
    · simp [line,hii] at hi
  | inr x =>
    change some (x.val i)=none at hi
    cases hi

variable {V : Type v} [Fintype V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable (J : SimpleGraph V) (Nbit : Bool→Set V)
variable (NX : ∀ q,Aline q→Set V)

def scheduledAdded (Aline : Q→Type w) (c : CellIndex S) : Type w :=
    match c with
    | Sum.inl a=>Aline a.2
    | Sum.inr _=>PUnit.{w+1}

noncomputable instance (c : CellIndex S) : Fintype (S.scheduledAdded Aline c) := by
  cases c <;> unfold scheduledAdded <;> infer_instance

def scheduledNeighborhood : ∀ c : CellIndex S,S.scheduledAdded Aline c→Set V
    | Sum.inl b,a=>NX b.2 a
    | Sum.inr _,_=>∅

noncomputable def builtData (hX : ∀ q,IsExtension J (NX q)) :
    CellExtensions J Nbit n (S.scheduledAdded Aline) where
  cell:=S.scheduledCell
  cover:=S.scheduled_cover
  disjoint:=S.scheduled_disjoint
  varyingAtMostOne:=S.scheduled_vary_one
  nonempty:=by
    intro c; cases c with
    | inl a => exact (hX a.2).1
    | inr x => change Nonempty PUnit.{w+1}; exact inferInstance
  lineNeighborhood:=S.scheduledNeighborhood NX
  lineExtension:=by
    intro c i hi
    cases c with
    | inl a=>exact hX a.2
    | inr x=>cases hi
  pointSingleton:=by
    intro c hfixed
    cases c with
    | inl a=>exact (hfixed a.1 (by simp [scheduledCell,line])).elim
    | inr x=>change Subsingleton PUnit.{w+1}; exact inferInstance

variable {J Nbit NX}

omit [Fintype V] [(q : Q) → Fintype (Aline q)] [DecidableEq Q] in
theorem target_line_variation (hX : ∀ q,IsExtension J (NX q)) (i : Fin n) (q : Q) :
    (S.builtData J Nbit NX hX).cell (Sum.inl (i,q)) i=none := by
  simp [builtData,scheduledCell,line]

end TargetSchedule
end DoubleCritical.Cube
