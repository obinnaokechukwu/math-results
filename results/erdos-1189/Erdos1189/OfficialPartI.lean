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
   The proof invokes the manuscript's actual count and area theorems. -/
module
public import Erdos1189.OfficialLimitTransfer
public import Erdos1189.AreaCountLower
public import Erdos1189.PrimeAreaAsymptotic

@[expose] public section
namespace Erdos1189
open Filter Asymptotics

theorem erdos_1189.parts.i :
    (fun k : ℕ ↦ Real.log (irreducibleCount k : ℝ)) ~[atTop] erdos_1189.parts.i.answer :=
  official_count_equivalent_of_area area_count_error primeArea_asymptotic

end Erdos1189
