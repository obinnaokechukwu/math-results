/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Exact statement head from FormalConjectures/ErdosProblems/1189.lean,
   last-file commit 4888f1467af0660082df51a44b7b6254f681ac4f.
   The manuscript proves the sharper leading constant for all large sizes. -/
module
public import Erdos1189.OfficialLimitTransfer
public import Erdos1189.MainTransfer
public import Erdos1189.DenseConstructionTheorem

@[expose] public section
namespace Erdos1189
open Filter Asymptotics

/-- The actual sharper asymptotic of the upstream real supremum, not
merely its previously known order of growth. -/
theorem official_sharp_reciprocal :
    maxReciprocalSum ~[atTop] (fun k : ℕ => (3/2-Real.log 2)*Real.log (k:ℝ)) := by
  have he : maxReciprocalSum = (fun k : ℕ => (enumeratedR k:ℝ)) :=
    funext official_reciprocal_eq
  rw [he]
  exact main_reciprocal_equivalent dense_construction

theorem erdos_1189.parts.iii :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer :=
  official_reciprocal_theta_of_sharp (main_reciprocal_equivalent dense_construction)

end Erdos1189
