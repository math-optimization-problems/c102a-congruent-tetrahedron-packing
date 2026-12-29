module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.GlobalDensity


@[expose] public section

namespace TetrahedronPacking

open scoped ENNReal

theorem upper_bound : c102a ≤ (24999999999999 : ℝ≥0∞) / 25000000000000 :=
  upper_bound_proof

end TetrahedronPacking
