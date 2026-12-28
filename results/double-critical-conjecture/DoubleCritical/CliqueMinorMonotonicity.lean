module

public import DoubleCritical.JoinMinorAndDegree

/-! Restrict a complete-minor branch certificate to any smaller order. -/

@[expose] public section
namespace DoubleCritical

universe u
variable {V : Type u}

theorem hasCliqueMinor_mono_order (G : SimpleGraph V) {a b : ℕ}
    (hab : a ≤ b) (hG : HasCliqueMinor G b) : HasCliqueMinor G a := by
  obtain ⟨B⟩ := hG
  let e : Fin a ↪ Fin b :=
    ⟨Fin.castLE hab, fun i j h => Fin.ext (congrArg (fun x : Fin b => x.val) h)⟩
  exact ⟨⟨fun i => B.branch (e i), fun i => B.connected (e i),
    fun i j he => B.disjoint _ _ (fun h => he (e.injective h)),
    fun i j he => B.between _ _ (fun h => he (e.injective h))⟩⟩

end DoubleCritical
