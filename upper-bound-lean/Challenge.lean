module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Upper Bound `C_{102a} ≤ 24999999999999 / 25000000000000` on the 3D Congruent Packing Density of the Regular Tetrahedron

Defines the solid regular tetrahedron
`Ktet := { x ∈ ℝ³ | -x 0 - x 1 - x 2 ≤ 1 ∧ -x 0 + x 1 + x 2 ≤ 1 ∧ x 0 - x 1 + x 2 ≤ 1 ∧ x 0 + x 1 - x 2 ≤ 1 }`
in `EuclideanSpace ℝ (Fin 3)`, congruent packings under arbitrary rigid motions `(x, R) ∈ ℝ³ × O(3)`
(which coincide with `ℝ³ × SO(3)` because `Ktet` is preserved by the orientation-reversing
reflection `(x 0, x 1, x 2) ↦ (x 1, x 0, x 2)`), upper Lebesgue packing density in balls
`Metric.ball 0 R`, and the supremum congruent packing density `c102a`.
-/

@[expose] public section

namespace TetrahedronPacking

open MeasureTheory Filter
open scoped ENNReal

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Solid regular tetrahedron `K_tet ⊂ ℝ³` with vertices `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. -/
def Ktet : Set E :=
  { x : E |
    -x 0 - x 1 - x 2 ≤ 1 ∧
    -x 0 + x 1 + x 2 ≤ 1 ∧
     x 0 - x 1 + x 2 ≤ 1 ∧
     x 0 + x 1 - x 2 ≤ 1 }

/-- Congruent copy `x + R K_tet` of the regular tetrahedron under a rigid motion `(x, R)`. -/
def rigidBody (g : E × (E ≃ₗᵢ[ℝ] E)) : Set E :=
  (fun y => g.1 + g.2 y) '' Ktet

/-- A set of rigid motions forms a congruent packing of `K_tet` if their interiors are pairwise disjoint. -/
def Packing (P : Set (E × (E ≃ₗᵢ[ℝ] E))) : Prop :=
  P.PairwiseDisjoint (fun g => interior (rigidBody g))

/-- Upper congruent packing density measured via outer Lebesgue volume in Euclidean balls `B(0, R)`. -/
noncomputable def upperDensity (P : Set (E × (E ≃ₗᵢ[ℝ] E))) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum congruent packing density `C_{102a}` of regular tetrahedra in `ℝ³`. -/
noncomputable def c102a : ℝ≥0∞ :=
  ⨆ P : Set (E × (E ≃ₗᵢ[ℝ] E)), ⨆ _ : Packing P, upperDensity P

/-- Main upper bound `C_{102a} ≤ 24999999999999 / 25000000000000 = 1 - 4 × 10⁻¹⁴`. -/
theorem upper_bound : c102a ≤ (24999999999999 : ℝ≥0∞) / 25000000000000 := by
  sorry

end TetrahedronPacking
