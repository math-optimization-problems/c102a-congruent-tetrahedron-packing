module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Sqrt


@[expose] public section

namespace TetrahedronPacking

open MeasureTheory Filter
open scoped ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

def Ktet : Set E :=
  { x : E |
    -x 0 - x 1 - x 2 ≤ 1 ∧
    -x 0 + x 1 + x 2 ≤ 1 ∧
     x 0 - x 1 + x 2 ≤ 1 ∧
     x 0 + x 1 - x 2 ≤ 1 }

def rigidBody (g : E × (E ≃ₗᵢ[ℝ] E)) : Set E :=
  (fun y => g.1 + g.2 y) '' Ktet

def Packing (P : Set (E × (E ≃ₗᵢ[ℝ] E))) : Prop :=
  P.PairwiseDisjoint (fun g => interior (rigidBody g))

noncomputable def upperDensity (P : Set (E × (E ≃ₗᵢ[ℝ] E))) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

noncomputable def c102a : ℝ≥0∞ :=
  ⨆ P : Set (E × (E ≃ₗᵢ[ℝ] E)), ⨆ _ : Packing P, upperDensity P


noncomputable def kappaParam : ℝ := 17 / 8
noncomputable def RtParam : ℝ := 91 / 100
noncomputable def RvParam : ℝ := 1 / 20
noncomputable def tTrimParam : ℝ := 1 / 10
noncomputable def rLocParam : ℝ := 2 / 85
noncomputable def s0Param : ℝ := 3 / 125000
noncomputable def s1Param : ℝ := 43 / 500000
noncomputable def s4Param : ℝ := 149 / 50000
noncomputable def s5Param : ℝ := 1191 / 2000
noncomputable def rho0Param : ℝ := s0Param * rLocParam
noncomputable def rho1Param : ℝ := s1Param * rLocParam
noncomputable def rho4Param : ℝ := s4Param * rLocParam
noncomputable def rho5Param : ℝ := s5Param * rLocParam
noncomputable def gLim1Param : ℝ := 42 / 100
noncomputable def gLim4Param : ℝ := 66 / 100
noncomputable def gLim5Param : ℝ := 6 / 100


def tetVert : Fin 4 → E
  | 0 => !₂[1, 1, 1]
  | 1 => !₂[1, -1, -1]
  | 2 => !₂[-1, 1, -1]
  | 3 => !₂[-1, -1, 1]

def tetFaceVal : Fin 4 → E → ℝ
  | 0, x => -x 0 - x 1 - x 2
  | 1, x => -x 0 + x 1 + x 2
  | 2, x =>  x 0 - x 1 + x 2
  | 3, x =>  x 0 + x 1 - x 2

noncomputable def tetFaceNormal : Fin 4 → E
  | 0 => !₂[-1 / √3, -1 / √3, -1 / √3]
  | 1 => !₂[-1 / √3,  1 / √3,  1 / √3]
  | 2 => !₂[ 1 / √3, -1 / √3,  1 / √3]
  | 3 => !₂[ 1 / √3,  1 / √3, -1 / √3]

def tetEdge : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

noncomputable def tetEdgePt (k : Fin 6) (t : ℝ) : E :=
  let e := tetEdge k
  tetVert e.1 + (t / (2 * √2)) • (tetVert e.2 - tetVert e.1)

end TetrahedronPacking
