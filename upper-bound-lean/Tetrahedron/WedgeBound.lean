module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.SphereMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory
open scoped ENNReal


def stdWedge (θ : ℝ) : Set E :=
  { u : E |
    inner ℝ u !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] ≤ 0 ∧
    inner ℝ u !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] ≤ 0 }

lemma measurableSet_stdWedge (θ : ℝ) : MeasurableSet (stdWedge θ) := by
  dsimp only [stdWedge]
  exact (isClosed_le (continuous_id.inner (continuous_const : Continuous fun _ : E => !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0]))
    (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
    (isClosed_le (continuous_id.inner (continuous_const : Continuous fun _ : E => !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0]))
      (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet

lemma measurableSet_stdWedge_shift_open (θ : ℝ) (x0 : E) :
    MeasurableSet { u : E |
      inner ℝ (u - x0) !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] < 0 ∧
      inner ℝ (u - x0) !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] < 0 } :=
  (isOpen_lt ((continuous_id.sub (continuous_const : Continuous fun _ : E => x0)).inner
    (continuous_const : Continuous fun _ : E => !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0]))
    (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
    (isOpen_lt ((continuous_id.sub (continuous_const : Continuous fun _ : E => x0)).inner
      (continuous_const : Continuous fun _ : E => !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0]))
      (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet

theorem exists_wedge_frame {θ : ℝ} {n1 n2 : E}
    (hθ0 : 0 < θ) (hθpi : θ < π)
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1)
    (hdot : inner ℝ n1 n2 = -Real.cos θ) :
    ∃ R : E ≃ₗᵢ[ℝ] E,
      R n1 = !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] ∧
      R n2 = !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_dbl : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcos_dbl' : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [hcos_dbl, Real.sin_sq_add_cos_sq (θ / 2)]
  have hn11 : inner ℝ n1 n1 = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have hn22 : inner ℝ n2 n2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2]; norm_num
  have hn21 : inner ℝ n2 n1 = -Real.cos θ := by rw [real_inner_comm]; exact hdot
  let e0 : E := (-(2 * Real.sin (θ / 2)))⁻¹ • (n1 + n2)
  let e1 : E := (2 * Real.cos (θ / 2))⁻¹ • (n1 - n2)
  let e2 : E := cross3 e0 e1
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [e0]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_add_left, inner_add_right,
        hn11, hn22, hdot, hn21]
      field_simp [hsin_pos.ne']; nlinarith [hcos_dbl']
    nlinarith [norm_nonneg e0]
  have he1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [e1]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left, inner_sub_right,
        hn11, hn22, hdot, hn21]
      field_simp [hcos_pos.ne']; nlinarith [hcos_dbl]
    nlinarith [norm_nonneg e1]
  have h01 : inner ℝ e0 e1 = 0 := by
    dsimp only [e0, e1]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_add_left, inner_sub_right,
      hn11, hn22, hdot, hn21]; ring
  have h02 : inner ℝ e0 e2 = 0 := cross3_orthogonal_left e0 e1
  have h12 : inner ℝ e1 e2 = 0 := cross3_orthogonal_right e0 e1
  have he2 : ‖e2‖ = 1 := by
    have hsq : ‖e2‖ ^ 2 = 1 := by dsimp only [e2]; rw [cross3_norm_sq, he0, he1, h01]; norm_num
    nlinarith [norm_nonneg e2]
  refine ⟨isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12, ?_, ?_⟩
  · have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 he2 h01 h02 h12 n1
    ext i; fin_cases i
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n1) 0 = -Real.sin (θ / 2)
      rw [hc.1]; dsimp only [e0]; simp only [inner_smul_right, inner_add_right, hn11, hdot]
      field_simp [hsin_pos.ne']; nlinarith [hcos_dbl']
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n1) 1 = Real.cos (θ / 2)
      rw [hc.2.1]; dsimp only [e1]; simp only [inner_smul_right, inner_sub_right, hn11, hdot]
      field_simp [hcos_pos.ne']; nlinarith [hcos_dbl]
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n1) 2 = 0
      rw [hc.2.2]
      have hcomb : n1 = (-Real.sin (θ / 2)) • e0 + (Real.cos (θ / 2)) • e1 := by
        dsimp only [e0, e1]; rw [smul_smul, smul_smul, smul_add, smul_sub]
        have h1 : -Real.sin (θ / 2) * (-(2 * Real.sin (θ / 2)))⁻¹ = (1 / 2 : ℝ) := by field_simp [hsin_pos.ne']
        have h2 : Real.cos (θ / 2) * (2 * Real.cos (θ / 2))⁻¹ = (1 / 2 : ℝ) := by field_simp [hcos_pos.ne']
        rw [h1, h2]; ext j; simp; ring
      conv_lhs => rw [hcomb]
      have h1e : inner ℝ ((-Real.sin (θ / 2)) • e0) e2 = 0 := by rw [inner_smul_left, h02, mul_zero]
      have h2e : inner ℝ ((Real.cos (θ / 2)) • e1) e2 = 0 := by rw [inner_smul_left, h12, mul_zero]
      rw [inner_add_left, h1e, h2e, add_zero]
  · have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 he2 h01 h02 h12 n2
    ext i; fin_cases i
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n2) 0 = -Real.sin (θ / 2)
      rw [hc.1]; dsimp only [e0]; simp only [inner_smul_right, inner_add_right, hn22, hn21]
      field_simp [hsin_pos.ne']; nlinarith [hcos_dbl']
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n2) 1 = -Real.cos (θ / 2)
      rw [hc.2.1]; dsimp only [e1]; simp only [inner_smul_right, inner_sub_right, hn22, hn21]
      field_simp [hcos_pos.ne']; nlinarith [hcos_dbl]
    · change (isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12 n2) 2 = 0
      rw [hc.2.2]
      have hcomb : n2 = (-Real.sin (θ / 2)) • e0 + (-Real.cos (θ / 2)) • e1 := by
        dsimp only [e0, e1]; rw [smul_smul, smul_smul, smul_add, smul_sub]
        have h1 : -Real.sin (θ / 2) * (-(2 * Real.sin (θ / 2)))⁻¹ = (1 / 2 : ℝ) := by field_simp [hsin_pos.ne']
        have h2 : -Real.cos (θ / 2) * (2 * Real.cos (θ / 2))⁻¹ = -(1 / 2 : ℝ) := by field_simp [hcos_pos.ne']
        rw [h1, h2]; ext j; simp; ring
      conv_lhs => rw [hcomb]
      have h1e : inner ℝ ((-Real.sin (θ / 2)) • e0) e2 = 0 := by rw [inner_smul_left, h02, mul_zero]
      have h2e : inner ℝ ((-Real.cos (θ / 2)) • e1) e2 = 0 := by rw [inner_smul_left, h12, mul_zero]
      rw [inner_add_left, h1e, h2e, add_zero]

theorem sigma_stdWedge_eq {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    sigma (stdWedge θ) = θ / (2 * π) := by
  have hle : sigma (stdWedge θ) ≤ θ / (2 * π) := by
    have hub := sigma_le_of_inner_ub (measurableSet_stdWedge θ)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun _ _ => hθ0.le) (g := fun _ => θ) fun z hz => by
        have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
        have hsub : { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ stdWedge θ } ⊆ Set.Icc (-(θ / 2)) (θ / 2) := by
          rintro φ ⟨⟨hφ1, hφ2⟩, h1, h2⟩
          simp only [spherePt, inner_E_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_zero, add_zero] at h1 h2
          have hs1 : Real.sqrt (1 - z ^ 2) * Real.sin (φ - θ / 2) ≤ 0 := by
            have heq : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * Real.cos (θ / 2) =
                Real.sqrt (1 - z ^ 2) * Real.sin (φ - θ / 2) := by rw [Real.sin_sub]; ring
            linarith
          have hs2 : 0 ≤ Real.sqrt (1 - z ^ 2) * Real.sin (φ + θ / 2) := by
            have heq : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * -Real.cos (θ / 2) =
                -(Real.sqrt (1 - z ^ 2) * Real.sin (φ + θ / 2)) := by rw [Real.sin_add]; ring
            linarith
          have hsin1 : Real.sin (φ - θ / 2) ≤ 0 := by nlinarith only [hr_pos, hs1]
          have hsin2 : 0 ≤ Real.sin (φ + θ / 2) := by nlinarith only [hr_pos, hs2]
          constructor
          · by_contra hlt; push Not at hlt
            rcases lt_or_ge (φ + θ / 2) (-π) with hsmall | hmid
            · have : 0 < Real.sin (φ - θ / 2) := by
                have hshift : Real.sin (φ - θ / 2) = Real.sin (φ - θ / 2 + 2 * π) :=
                  (Real.sin_add_two_pi _).symm
                rw [hshift]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
              linarith
            · have : Real.sin (φ + θ / 2) < 0 := by
                have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(φ + θ / 2)) (by linarith)
                rw [Real.sin_neg] at hpos; linarith
              linarith
          · by_contra hgt; push Not at hgt
            rcases lt_or_ge π (φ - θ / 2) with hbig | hmid
            · have : Real.sin (φ + θ / 2) < 0 := by
                have hshift : Real.sin (φ + θ / 2) = Real.sin (φ + θ / 2 - 2 * π) :=
                  (Real.sin_sub_two_pi _).symm
                rw [hshift]
                have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(φ + θ / 2 - 2 * π)) (by linarith)
                rw [Real.sin_neg] at hpos; linarith
              linarith
            · have : 0 < Real.sin (φ - θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
              linarith
        have hm_phi : MeasurableSet { φ : ℝ | spherePt z φ ∈ stdWedge θ } :=
          (measurableSet_stdWedge θ).preimage (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
        have heq : (∫⁻ φ in Set.Ioo (-π) π, Set.indicator (stdWedge θ) (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
            volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ stdWedge θ }) := by
          have hfn : (fun φ => Set.indicator (stdWedge θ) (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
              Set.indicator { φ : ℝ | spherePt z φ ∈ stdWedge θ } (fun _ => (1 : ℝ≥0∞)) := by
            ext φ; simp [Set.indicator]
          rw [hfn, setLIntegral_indicator hm_phi, setLIntegral_const, one_mul]
          congr 1; ext φ; simp [Set.mem_inter_iff, and_comm]
        rw [heq]
        calc volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ stdWedge θ })
            ≤ volume (Set.Icc (-(θ / 2)) (θ / 2)) := measure_mono hsub
          _ = ENNReal.ofReal θ := by rw [Real.volume_Icc]; congr 1; ring
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)] at hub
    have hrew : (1 - -1) * θ / (4 * π) = θ / (2 * π) := by ring
    rwa [hrew] at hub
  have hge : θ / (2 * π) ≤ sigma (stdWedge θ) := by
    let A : Set E := { u : E |
      inner ℝ u !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] < 0 ∧
      inner ℝ u !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] < 0 }
    have hmA : MeasurableSet A := by
      have := measurableSet_stdWedge_shift_open θ 0
      simpa [A] using this
    have hlb := sigma_ge_of_inner_lb hmA
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun _ _ => hθ0.le) (g := fun _ => θ) fun z hz => by
        have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
        have hsub : Set.Ioo (-(θ / 2)) (θ / 2) ⊆ { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ A } := by
          intro φ hφ
          refine ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_, ?_⟩
          · simp only [spherePt, inner_E_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, add_zero]
            have h1 : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * Real.cos (θ / 2) =
                Real.sqrt (1 - z ^ 2) * Real.sin (φ - θ / 2) := by rw [Real.sin_sub]; ring
            rw [h1]
            have hneg := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2] : 0 < -(φ - θ / 2)) (by linarith [hφ.1])
            rw [Real.sin_neg] at hneg; nlinarith only [hr_pos, hneg]
          · simp only [spherePt, inner_E_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, add_zero]
            have h2 : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * -Real.cos (θ / 2) =
                -(Real.sqrt (1 - z ^ 2) * Real.sin (φ + θ / 2)) := by rw [Real.sin_add]; ring
            rw [h2]
            have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1] : 0 < φ + θ / 2) (by linarith [hφ.2])
            nlinarith only [hr_pos, hpos]
        calc ENNReal.ofReal θ
            = volume (Set.Ioo (-(θ / 2)) (θ / 2)) := by rw [Real.volume_Ioo]; congr 1; ring
          _ = ∫⁻ _φ in Set.Ioo (-(θ / 2)) (θ / 2), (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
          _ = ∫⁻ φ in Set.Ioo (-(θ / 2)) (θ / 2), Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) :=
              setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => by
                rw [Set.indicator_of_mem (show spherePt z φ ∈ A from (hsub hφ).2)]
          _ ≤ ∫⁻ φ in Set.Ioo (-π) π, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) :=
              lintegral_mono_set fun φ hφ => (hsub hφ).1
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)] at hlb
    have hrew : (1 - -1) * θ / (4 * π) = θ / (2 * π) := by ring
    rw [hrew] at hlb
    exact le_trans hlb (sigma_mono fun u ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
  exact le_antisymm hle hge

theorem sigma_centered_wedge_eq {θ : ℝ} {n1 n2 : E}
    (hθ0 : 0 < θ) (hθpi : θ < π) (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1)
    (hdot : inner ℝ n1 n2 = -Real.cos θ) :
    sigma { u : E | inner ℝ u n1 ≤ 0 ∧ inner ℝ u n2 ≤ 0 } = θ / (2 * π) := by
  rcases exists_wedge_frame hθ0 hθpi hn1 hn2 hdot with ⟨R, hRn1, hRn2⟩
  have hpre : { u : E | inner ℝ u n1 ≤ 0 ∧ inner ℝ u n2 ≤ 0 } = R ⁻¹' stdWedge θ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, stdWedge]
    rw [← R.inner_map_map u n1, ← R.inner_map_map u n2, hRn1, hRn2]
  rw [hpre, sigma_preimage_isometry, sigma_stdWedge_eq hθ0 hθpi]

theorem sigma_centered_open_wedge_eq {θ : ℝ} {n1 n2 : E}
    (hθ0 : 0 < θ) (hθpi : θ < π) (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1)
    (hdot : inner ℝ n1 n2 = -Real.cos θ) :
    sigma { u : E | inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 } = θ / (2 * π) := by
  rcases exists_wedge_frame hθ0 hθpi hn1 hn2 hdot with ⟨R, hRn1, hRn2⟩
  have hpre : { u : E | inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 } =
      R ⁻¹' { v : E |
        inner ℝ v !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] < 0 ∧
        inner ℝ v !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] < 0 } := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← R.inner_map_map u n1, ← R.inner_map_map u n2, hRn1, hRn2]
  rw [hpre, sigma_preimage_isometry]
  let A : Set E := { v : E |
    inner ℝ v !₂[-Real.sin (θ / 2), Real.cos (θ / 2), 0] < 0 ∧
    inner ℝ v !₂[-Real.sin (θ / 2), -Real.cos (θ / 2), 0] < 0 }
  apply le_antisymm
  · exact le_trans (sigma_mono (show A ⊆ stdWedge θ from fun v ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩))
      (le_of_eq (sigma_stdWedge_eq hθ0 hθpi))
  · have hmA : MeasurableSet A := by
      have := measurableSet_stdWedge_shift_open θ 0
      simpa [A] using this
    have hlb := sigma_ge_of_inner_lb hmA
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun _ _ => hθ0.le) (g := fun _ => θ) fun z hz => by
        have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
        have hsub : Set.Ioo (-(θ / 2)) (θ / 2) ⊆ { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ A } := by
          intro φ hφ
          refine ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_, ?_⟩
          · simp only [spherePt, inner_E_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, add_zero]
            have h1 : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * Real.cos (θ / 2) =
                Real.sqrt (1 - z ^ 2) * Real.sin (φ - θ / 2) := by rw [Real.sin_sub]; ring
            rw [h1]
            have hneg := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2] : 0 < -(φ - θ / 2)) (by linarith [hφ.1])
            rw [Real.sin_neg] at hneg; nlinarith only [hr_pos, hneg]
          · simp only [spherePt, inner_E_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, add_zero]
            have h2 : Real.sqrt (1 - z ^ 2) * Real.cos φ * -Real.sin (θ / 2) +
                Real.sqrt (1 - z ^ 2) * Real.sin φ * -Real.cos (θ / 2) =
                -(Real.sqrt (1 - z ^ 2) * Real.sin (φ + θ / 2)) := by rw [Real.sin_add]; ring
            rw [h2]
            have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1] : 0 < φ + θ / 2) (by linarith [hφ.2])
            nlinarith only [hr_pos, hpos]
        calc ENNReal.ofReal θ
            = volume (Set.Ioo (-(θ / 2)) (θ / 2)) := by rw [Real.volume_Ioo]; congr 1; ring
          _ = ∫⁻ _φ in Set.Ioo (-(θ / 2)) (θ / 2), (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
          _ = ∫⁻ φ in Set.Ioo (-(θ / 2)) (θ / 2), Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) :=
              setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => by
                rw [Set.indicator_of_mem (show spherePt z φ ∈ A from (hsub hφ).2)]
          _ ≤ ∫⁻ φ in Set.Ioo (-π) π, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) :=
              lintegral_mono_set fun φ hφ => (hsub hφ).1
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1)] at hlb
    have hrew : (1 - -1) * θ / (4 * π) = θ / (2 * π) := by ring
    rwa [hrew] at hlb


private lemma exists_strip_frame {θ : ℝ} {n1 n2 : E}
    (hθ0 : 0 < θ) (hθpi : θ < π) (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1)
    (hdot : inner ℝ n1 n2 = -Real.cos θ) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R n1 = !₂[0, 0, 1] ∧ R n2 = !₂[Real.sin θ, 0, -Real.cos θ] := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let e2 : E := n1
  let e0 : E := (Real.sin θ)⁻¹ • (n2 + (Real.cos θ) • n1)
  let e1 : E := cross3 e2 e0
  have hn11 : inner ℝ n1 n1 = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have hn22 : inner ℝ n2 n2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2]; norm_num
  have hn21 : inner ℝ n2 n1 = -Real.cos θ := by rw [real_inner_comm]; exact hdot
  have h02 : inner ℝ e0 e2 = 0 := by
    dsimp only [e0, e2]; simp only [inner_smul_left, inner_add_left, conj_trivial, hn21, hn11]; ring
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [e0]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_add_left, inner_add_right,
        hn11, hn22, hdot, hn21]
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp [hsin_pos.ne']; nlinarith
    nlinarith [norm_nonneg e0]
  have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm]; exact h02
  have h01 : inner ℝ e0 e1 = 0 := cross3_orthogonal_right e2 e0
  have h12 : inner ℝ e1 e2 = 0 := by rw [real_inner_comm]; exact cross3_orthogonal_left e2 e0
  have he1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by dsimp only [e1]; rw [cross3_norm_sq, hn1, he0, h20]; norm_num
    nlinarith [norm_nonneg e1]
  refine ⟨isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12, ?_, ?_⟩
  · have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 hn1 h01 h02 h12 n1
    ext i; fin_cases i
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n1) 0 = 0; rw [hc.1]; exact h20
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n1) 1 = 0
      rw [hc.2.1]; rw [real_inner_comm]; exact h12
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n1) 2 = 1; rw [hc.2.2]; exact hn11
  · have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 hn1 h01 h02 h12 n2
    have hcomb : n2 = Real.sin θ • e0 + (-Real.cos θ) • e2 := by
      dsimp only [e0, e2]; rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, neg_smul]; abel
    ext i; fin_cases i
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n2) 0 = Real.sin θ
      have hs1 := inner_smul_left (𝕜 := ℝ) (x := e0) (y := e0) (r := Real.sin θ)
      have hs2 := inner_smul_left (𝕜 := ℝ) (x := e2) (y := e0) (r := -Real.cos θ)
      rw [hc.1, hcomb, inner_add_left, hs1, hs2, real_inner_self_eq_norm_sq, he0, h20]; simp
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n2) 1 = 0
      have hs1 := inner_smul_left (𝕜 := ℝ) (x := e0) (y := e1) (r := Real.sin θ)
      have hs2 := inner_smul_left (𝕜 := ℝ) (x := e2) (y := e1) (r := -Real.cos θ)
      rw [hc.2.1, hcomb, inner_add_left, hs1, hs2, h01,
        show inner ℝ e2 e1 = 0 by rw [real_inner_comm]; exact h12]; simp
    · change (isometryOfFrame e0 e1 e2 he0 he1 hn1 h01 h02 h12 n2) 2 = -Real.cos θ
      rw [hc.2.2]; exact hn21


private lemma sigma_acute_neg_strip_le {θ d : ℝ} {n1 n2 : E}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ π / 2)
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos θ)
    (hd : 0 ≤ d) :
    sigma { u : E | -d ≤ inner ℝ u n1 ∧ inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 } ≤ d / 4 := by
  have hθpi : θ < π := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_half⟩
  rcases exists_strip_frame hθ0 hθpi hn1 hn2 hdot with ⟨R, hRn1, hRn2⟩
  have hpre : { u : E | -d ≤ inner ℝ u n1 ∧ inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 } =
      R ⁻¹' { v : E | -d ≤ v 2 ∧ v 2 < 0 ∧ Real.sin θ * v 0 - Real.cos θ * v 2 < 0 } := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : inner ℝ u n1 = (R u) 2 := by rw [← R.inner_map_map, hRn1, inner_E_eq]; simp
    have h2 : inner ℝ u n2 = Real.sin θ * (R u) 0 - Real.cos θ * (R u) 2 := by
      rw [← R.inner_map_map, hRn2, inner_E_eq]; simp; ring
    rw [h1, h2]
  rw [hpre, sigma_preimage_isometry]
  let S : Set E := { v : E | -d ≤ v 2 ∧ v 2 < 0 ∧ Real.sin θ * v 0 - Real.cos θ * v 2 < 0 }
  have hmS : MeasurableSet S :=
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 2).measurable).inter
      ((measurableSet_lt (PiLp.continuous_apply 2 _ 2).measurable measurable_const).inter
        (measurableSet_lt ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).measurable measurable_const))
  let g_ub : ℝ → ℝ := Set.indicator (Set.Ico (-d) 0) (fun _ => π)
  have hg_int : IntegrableOn g_ub (Set.Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ico
  have hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g_ub z := fun z _ => by
    dsimp only [g_ub]; by_cases h : z ∈ Set.Ico (-d) 0 <;> simp [Set.indicator, h, Real.pi_pos.le]
  have hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≤
        ENNReal.ofReal (g_ub z) := by
    intro z hz
    by_cases hzc : z ∈ Set.Ico (-d) 0
    · rw [show g_ub z = π from Set.indicator_of_mem hzc (fun _ => π)]
      have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
      have hsub : { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S } ⊆
          Set.Ioo (-π) (-(π / 2)) ∪ Set.Icc (π / 2) π ∪ {-(π / 2)} := by
        rintro φ ⟨⟨hφ1, hφ2⟩, _, _, hineq⟩
        simp only [spherePt, Matrix.cons_val_zero, Matrix.cons_val] at hineq
        have hsr_pos : 0 < Real.sin θ * Real.sqrt (1 - z ^ 2) := mul_pos hsin_pos hr_pos
        have hcos_le : Real.cos φ ≤ 0 := by nlinarith only [hineq, hsr_pos, hcos_nn, hzc.2]
        have hnot : φ ∉ Set.Ioo (-(π / 2)) (π / 2) := fun h =>
          not_lt.mpr hcos_le (Real.cos_pos_of_mem_Ioo h)
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl (Or.inl ⟨hφ1, hlt⟩)
          · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hge, hφ2.le⟩)
      have hm_phi : MeasurableSet { φ : ℝ | spherePt z φ ∈ S } :=
        hmS.preimage (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
      have h1 : (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
          volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S }) := by
        have heq : (fun φ => Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
            Set.indicator { φ : ℝ | spherePt z φ ∈ S } (fun _ => (1 : ℝ≥0∞)) := by
          ext φ; simp [Set.indicator]
        rw [heq, setLIntegral_indicator hm_phi, setLIntegral_const, one_mul]
        congr 1; ext φ; simp [Set.mem_inter_iff, and_comm]
      rw [h1]
      calc volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S })
          ≤ volume (Set.Ioo (-π) (-(π / 2)) ∪ Set.Icc (π / 2) π ∪ {-(π / 2)}) := measure_mono hsub
        _ ≤ volume (Set.Ioo (-π) (-(π / 2)) ∪ Set.Icc (π / 2) π) + volume ({-(π / 2)} : Set ℝ) :=
            measure_union_le _ _
        _ = volume (Set.Ioo (-π) (-(π / 2)) ∪ Set.Icc (π / 2) π) := by simp
        _ ≤ volume (Set.Ioo (-π) (-(π / 2))) + volume (Set.Icc (π / 2) π) := measure_union_le _ _
        _ = ENNReal.ofReal π := by
            rw [Real.volume_Ioo, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
            congr 1; ring
    · rw [show g_ub z = 0 from Set.indicator_of_notMem hzc (fun _ => π), ENNReal.ofReal_zero]
      have h0 : ∀ φ ∈ Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) = 0 := by
        intro φ _; refine Set.indicator_of_notMem (s := S) (fun hm => hzc ⟨hm.1, hm.2.1⟩) _
      rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
  have hub := sigma_le_of_inner_ub hmS hg_int hg_nn hslice
  have hint_le : ∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z ≤ d * π := by
    dsimp only [g_ub]
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : (volume (Set.Ioo (-1 : ℝ) 1 ∩ Set.Ico (-d) 0)).toReal ≤ d := by
      have hsub : volume (Set.Ioo (-1 : ℝ) 1 ∩ Set.Ico (-d) 0) ≤ volume (Set.Ico (-d) 0) :=
        measure_mono Set.inter_subset_right
      rw [Real.volume_Ico] at hsub
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      rw [ENNReal.toReal_ofReal (by linarith)] at h1; linarith
    exact mul_le_mul_of_nonneg_right hvol Real.pi_pos.le
  have h4pi : 0 < 4 * π := by positivity
  calc sigma S
      ≤ (∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z) / (4 * π) := hub
    _ ≤ (d * π) / (4 * π) := div_le_div_of_nonneg_right hint_le h4pi.le
    _ = d / 4 := by field_simp [Real.pi_ne_zero]

theorem sigma_shifted_open_wedge_ge_acute {θ g : ℝ} {n1 n2 x0 : E}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ π / 2)
    (hsin_ge_half : 1 / 2 ≤ Real.sin (θ / 2))
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1)
    (hdot : inner ℝ n1 n2 = -Real.cos θ)
    (hg_nn : 0 ≤ g) (hx0 : ‖x0‖ ≤ g) :
    θ / (2 * π) - (Real.sin (θ / 2) / 2) * g ≤
      sigma { u : E | inner ℝ (u - x0) n1 < 0 ∧ inner ℝ (u - x0) n2 < 0 } := by
  have hθpi : θ < π := by linarith [Real.pi_pos]
  let W0 : Set E := { u : E | inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 }
  let W : Set E := { u : E | inner ℝ (u - x0) n1 < 0 ∧ inner ℝ (u - x0) n2 < 0 }
  set d1 : ℝ := max 0 (-inner ℝ x0 n1)
  set d2 : ℝ := max 0 (-inner ℝ x0 n2)
  let S1 : Set E := { u : E | -d1 ≤ inner ℝ u n1 ∧ inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 }
  let S2 : Set E := { u : E | -d2 ≤ inner ℝ u n2 ∧ inner ℝ u n2 < 0 ∧ inner ℝ u n1 < 0 }
  have hsub : W0 ⊆ W ∪ (S1 ∪ S2) := by
    intro u ⟨hu1, hu2⟩
    by_cases h1 : inner ℝ (u - x0) n1 < 0
    · by_cases h2 : inner ℝ (u - x0) n2 < 0
      · exact Or.inl ⟨h1, h2⟩
      · right; right; rw [inner_sub_left, not_lt] at h2
        have hle : -d2 ≤ inner ℝ u n2 := by dsimp only [d2]; linarith [le_max_right (0 : ℝ) (-inner ℝ x0 n2)]
        exact ⟨hle, hu2, hu1⟩
    · right; left; rw [inner_sub_left, not_lt] at h1
      have hle : -d1 ≤ inner ℝ u n1 := by dsimp only [d1]; linarith [le_max_right (0 : ℝ) (-inner ℝ x0 n1)]
      exact ⟨hle, hu1, hu2⟩
  have hW0_eq : sigma W0 = θ / (2 * π) := sigma_centered_open_wedge_eq hθ0 hθpi hn1 hn2 hdot
  have hS1_le : sigma S1 ≤ d1 / 4 :=
    sigma_acute_neg_strip_le hθ0 hθ_half hn1 hn2 hdot (le_max_left _ _)
  have hS2_le : sigma S2 ≤ d2 / 4 :=
    sigma_acute_neg_strip_le hθ0 hθ_half hn2 hn1 (by rw [real_inner_comm]; exact hdot) (le_max_left _ _)
  have hd_sum : d1 + d2 ≤ 2 * Real.sin (θ / 2) * g := by
    have hnorm_sum : ‖n1 + n2‖ = 2 * Real.sin (θ / 2) := by
      have hsq : ‖n1 + n2‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
        rw [norm_add_sq_real, hn1, hn2, hdot]
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        linarith
      nlinarith [norm_nonneg (n1 + n2), hsin_ge_half]
    have h1_le : -inner ℝ x0 n1 ≤ g := by
      have := (abs_le.mp (abs_real_inner_le_norm x0 n1)).1; rw [hn1, mul_one] at this; linarith
    have h2_le : -inner ℝ x0 n2 ≤ g := by
      have := (abs_le.mp (abs_real_inner_le_norm x0 n2)).1; rw [hn2, mul_one] at this; linarith
    have h12_le : -inner ℝ x0 n1 + -inner ℝ x0 n2 ≤ 2 * Real.sin (θ / 2) * g := by
      have hcs := (abs_le.mp (abs_real_inner_le_norm x0 (n1 + n2))).1
      rw [inner_add_right, hnorm_sum] at hcs
      nlinarith [hsin_ge_half, hx0]
    dsimp only [d1, d2]
    rcases le_total 0 (-inner ℝ x0 n1) with ha | ha <;> rcases le_total 0 (-inner ℝ x0 n2) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact h12_le
    · rw [max_eq_right ha, max_eq_left hb]; nlinarith
    · rw [max_eq_left ha, max_eq_right hb]; nlinarith
    · rw [max_eq_left ha, max_eq_left hb]; nlinarith
  have hcov : sigma W0 ≤ sigma W + sigma S1 + sigma S2 := by
    calc sigma W0
        ≤ sigma (W ∪ (S1 ∪ S2)) := sigma_mono hsub
      _ ≤ sigma W + sigma (S1 ∪ S2) := sigma_union_le _ _
      _ ≤ sigma W + (sigma S1 + sigma S2) := add_le_add le_rfl (sigma_union_le _ _)
      _ = sigma W + sigma S1 + sigma S2 := by ring
  linarith


private lemma arcsin_div_le_of_le {t tm : ℝ} (ht0 : 0 ≤ t) (htm0 : 0 < tm) (htm1 : tm < 1) (hle : t ≤ tm) :
    Real.arcsin t ≤ (Real.arcsin tm / tm) * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Real.arcsin_zero]
  rcases eq_or_lt_of_le hle with rfl | ht_lt
  · rw [div_mul_cancel₀ _ htm0.ne']
  have h1 := exists_hasDerivAt_eq_slope Real.arcsin (fun x => 1 / Real.sqrt (1 - x ^ 2)) ht_pos
    Real.continuous_arcsin.continuousOn
    (fun x hx => Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2, htm1]))
  have h2 := exists_hasDerivAt_eq_slope Real.arcsin (fun x => 1 / Real.sqrt (1 - x ^ 2)) ht_lt
    Real.continuous_arcsin.continuousOn
    (fun x hx => Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2, htm1]))
  rcases h1 with ⟨c1, ⟨hc1_0, hc1_t⟩, hslope1⟩
  rcases h2 with ⟨c2, ⟨hc2_t, hc2_m⟩, hslope2⟩
  rw [Real.arcsin_zero, sub_zero, sub_zero] at hslope1
  have hder_le : 1 / Real.sqrt (1 - c1 ^ 2) ≤ 1 / Real.sqrt (1 - c2 ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (by nlinarith [hc2_t, hc2_m, htm1]))
    apply Real.sqrt_le_sqrt
    nlinarith [hc1_0, hc1_t, hc2_t]
  have hslope_le : Real.arcsin t / t ≤ (Real.arcsin tm - Real.arcsin t) / (tm - t) := by linarith
  have hcross : Real.arcsin t * (tm - t) ≤ (Real.arcsin tm - Real.arcsin t) * t := by
    have := (div_le_div_iff₀ ht_pos (by linarith : 0 < tm - t)).mp hslope_le
    linarith
  have hmul : Real.arcsin t * tm ≤ Real.arcsin tm * t := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ htm0]; linarith

private lemma sigma_tet_pos_strip_le {h1 g_lim : ℝ} {n1 n2 : E}
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hh1_pos : 0 < h1) (hh1_le : h1 ≤ g_lim)
    (hg_lt : g_lim < 2 * √2 / 3) :
    sigma { u : E | 0 < inner ℝ u n1 ∧ inner ℝ u n1 ≤ h1 ∧ inner ℝ u n2 ≤ 0 } ≤
      cUpTet g_lim * h1 := by
  have hsin_pos : 0 < Real.sin thetaTet := Real.sin_pos_of_pos_of_lt_pi thetaTet_pos thetaTet_lt_pi
  have hg_pos : 0 < g_lim := lt_of_lt_of_le hh1_pos hh1_le
  have hg_lt1 : g_lim < 1 := by
    have : 2 * √2 / 3 < 1 := by linarith [sqrt_two_lt]
    linarith
  have h1g2 : 0 < 1 - g_lim ^ 2 := by nlinarith
  set denom : ℝ := 2 * √2 * Real.sqrt (1 - g_lim ^ 2)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  set tm : ℝ := g_lim / denom
  have htm_pos : 0 < tm := div_pos hg_pos hdenom_pos
  have htm_lt1 : tm < 1 := by
    dsimp only [tm, denom]; rw [div_lt_one hdenom_pos]
    have hsq : g_lim ^ 2 < (2 * √2 * Real.sqrt (1 - g_lim ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1g2.le]
      have hg9 : 9 * g_lim ^ 2 < 8 := by
        have h1 : g_lim ^ 2 < (2 * √2 / 3) ^ 2 := by nlinarith
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
      linarith
    nlinarith [hdenom_pos]
  set Cu : ℝ := (Real.arcsin tm / tm) / denom
  have hCu_nn : 0 ≤ Cu := by
    dsimp only [Cu]; exact div_nonneg (div_nonneg (Real.arcsin_nonneg.mpr htm_pos.le) htm_pos.le) hdenom_pos.le
  rcases exists_strip_frame thetaTet_pos thetaTet_lt_pi hn1 hn2 hdot with ⟨R, hRn1, hRn2⟩
  have hpre : { u : E | 0 < inner ℝ u n1 ∧ inner ℝ u n1 ≤ h1 ∧ inner ℝ u n2 ≤ 0 } =
      R ⁻¹' { v : E | 0 < v 2 ∧ v 2 ≤ h1 ∧ Real.sin thetaTet * v 0 - Real.cos thetaTet * v 2 ≤ 0 } := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h1' : inner ℝ u n1 = (R u) 2 := by rw [← R.inner_map_map, hRn1, inner_E_eq]; simp
    have h2' : inner ℝ u n2 = Real.sin thetaTet * (R u) 0 - Real.cos thetaTet * (R u) 2 := by
      rw [← R.inner_map_map, hRn2, inner_E_eq]; simp; ring
    rw [h1', h2']
  rw [hpre, sigma_preimage_isometry]
  let S : Set E := { v : E | 0 < v 2 ∧ v 2 ≤ h1 ∧ Real.sin thetaTet * v 0 - Real.cos thetaTet * v 2 ≤ 0 }
  have hmS : MeasurableSet S :=
    (measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 2).measurable).inter
      ((measurableSet_le (PiLp.continuous_apply 2 _ 2).measurable measurable_const).inter
        (measurableSet_le ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).measurable measurable_const))
  let g_ub : ℝ → ℝ := Set.indicator (Set.Ioc 0 h1) (fun z => π + 2 * Cu * z)
  have hg_int : IntegrableOn g_ub (Set.Ioo (-1 : ℝ) 1) volume :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).indicator measurableSet_Ioc
  have hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g_ub z := fun z _ => by
    dsimp only [g_ub]; by_cases h : z ∈ Set.Ioc 0 h1
    · rw [Set.indicator_of_mem h]; have := h.1; positivity
    · rw [Set.indicator_of_notMem h]
  have hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≤
        ENNReal.ofReal (g_ub z) := by
    intro z hz
    by_cases hzc : z ∈ Set.Ioc 0 h1
    · rw [show g_ub z = π + 2 * Cu * z from Set.indicator_of_mem hzc (fun z => π + 2 * Cu * z)]
      have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
      have hrz_ge : Real.sqrt (1 - g_lim ^ 2) ≤ Real.sqrt (1 - z ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hzc.1, hzc.2, hh1_le])
      set tz : ℝ := z / (2 * √2 * Real.sqrt (1 - z ^ 2))
      have htz_pos : 0 < tz := div_pos hzc.1 (by positivity)
      have htz_le : tz ≤ tm := by
        dsimp only [tz, tm, denom]
        calc z / (2 * √2 * Real.sqrt (1 - z ^ 2))
            ≤ z / (2 * √2 * Real.sqrt (1 - g_lim ^ 2)) :=
              div_le_div_of_nonneg_left hzc.1.le hdenom_pos (by nlinarith [Real.sqrt_nonneg 2, hrz_ge])
          _ ≤ g_lim / (2 * √2 * Real.sqrt (1 - g_lim ^ 2)) :=
              div_le_div_of_nonneg_right (le_trans hzc.2 hh1_le) hdenom_pos.le
      have hasin_le : Real.arcsin tz ≤ Cu * z := by
        have h1' := arcsin_div_le_of_le htz_pos.le htm_pos htm_lt1 htz_le
        have htz_z : tz ≤ z / denom :=
          div_le_div_of_nonneg_left hzc.1.le hdenom_pos (by dsimp only [denom]; nlinarith [Real.sqrt_nonneg 2, hrz_ge])
        have hfac_nn : 0 ≤ Real.arcsin tm / tm := div_nonneg (Real.arcsin_nonneg.mpr htm_pos.le) htm_pos.le
        have h2' := mul_le_mul_of_nonneg_left htz_z hfac_nn
        have heq : Cu * z = (Real.arcsin tm / tm) * (z / denom) := by dsimp only [Cu]; ring
        linarith
      set a : ℝ := Real.arcsin tz
      have ha_nn : 0 ≤ a := Real.arcsin_nonneg.mpr htz_pos.le
      have ha_lt : a < π / 2 := by
        dsimp only [a]; rw [← Real.arcsin_one]
        exact Real.arcsin_lt_arcsin (by linarith) (lt_of_le_of_lt htz_le htm_lt1) le_rfl
      have hsub : { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S } ⊆
          Set.Ioo (-π) (-(π / 2 - a)) ∪ Set.Icc (π / 2 - a) π ∪ {-(π / 2 - a)} := by
        rintro φ ⟨⟨hφ1, hφ2⟩, _, _, hineq⟩
        simp only [spherePt, Matrix.cons_val_zero, Matrix.cons_val] at hineq
        have hcos_le : Real.cos φ ≤ tz := by
          rw [sin_thetaTet_eq, cos_thetaTet] at hineq
          dsimp only [tz]; rw [le_div_iff₀ (by positivity)]
          linarith
        have hnot : φ ∉ Set.Ioo (-(π / 2 - a)) (π / 2 - a) := by
          intro hmem
          have hcos_gt : tz < Real.cos φ := by
            have habs : |φ| < π / 2 - a := abs_lt.mpr hmem
            have h1' : Real.cos (π / 2 - a) < Real.cos |φ| :=
              Real.strictAntiOn_cos ⟨abs_nonneg φ, by linarith⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ habs
            rw [Real.cos_abs, Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) (lt_of_le_of_lt htz_le htm_lt1).le] at h1'
            exact h1'
          linarith
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl (Or.inl ⟨hφ1, hlt⟩)
          · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hge, hφ2.le⟩)
      have hm_phi : MeasurableSet { φ : ℝ | spherePt z φ ∈ S } :=
        hmS.preimage (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
      have h1' : (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
          volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S }) := by
        have heq : (fun φ => Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
            Set.indicator { φ : ℝ | spherePt z φ ∈ S } (fun _ => (1 : ℝ≥0∞)) := by
          ext φ; simp [Set.indicator]
        rw [heq, setLIntegral_indicator hm_phi, setLIntegral_const, one_mul]
        congr 1; ext φ; simp [Set.mem_inter_iff, and_comm]
      rw [h1']
      calc volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S })
          ≤ volume (Set.Ioo (-π) (-(π / 2 - a)) ∪ Set.Icc (π / 2 - a) π ∪ {-(π / 2 - a)}) := measure_mono hsub
        _ ≤ volume (Set.Ioo (-π) (-(π / 2 - a)) ∪ Set.Icc (π / 2 - a) π) + volume ({-(π / 2 - a)} : Set ℝ) :=
            measure_union_le _ _
        _ = volume (Set.Ioo (-π) (-(π / 2 - a)) ∪ Set.Icc (π / 2 - a) π) := by simp
        _ ≤ volume (Set.Ioo (-π) (-(π / 2 - a))) + volume (Set.Icc (π / 2 - a) π) := measure_union_le _ _
        _ = ENNReal.ofReal (π + 2 * a) := by
            rw [Real.volume_Ioo, Real.volume_Icc,
              ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
            congr 1; ring
        _ ≤ ENNReal.ofReal (π + 2 * Cu * z) := ENNReal.ofReal_le_ofReal (by linarith)
    · rw [show g_ub z = 0 from Set.indicator_of_notMem hzc (fun z => π + 2 * Cu * z), ENNReal.ofReal_zero]
      have h0 : ∀ φ ∈ Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) = 0 := by
        intro φ _; refine Set.indicator_of_notMem (s := S) (fun hm => hzc ⟨hm.1, hm.2.1⟩) _
      rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
  have hub := sigma_le_of_inner_ub hmS hg_int hg_nn hslice
  have hint : ∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z = π * h1 + Cu * h1 ^ 2 := by
    dsimp only [g_ub]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioc 0 h1 = Set.Ioc 0 h1 :=
      Set.inter_eq_right.mpr fun z hz => ⟨by linarith [hz.1], lt_of_le_of_lt hz.2 (lt_of_le_of_lt hh1_le hg_lt1)⟩
    rw [hinter, ← intervalIntegral.integral_of_le hh1_pos.le,
      intervalIntegral.integral_add (f := fun _ => π) (g := fun x => 2 * Cu * x)
        intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul (2 * Cu), integral_id, smul_eq_mul]
    ring
  rw [hint] at hub
  have h4pi : 0 < 4 * π := by positivity
  have hquad : π * h1 + Cu * h1 ^ 2 ≤ (π + Cu * g_lim) * h1 := by
    have h12 : h1 ^ 2 ≤ g_lim * h1 := by nlinarith only [hh1_pos, hh1_le]
    have hmul : Cu * h1 ^ 2 ≤ Cu * (g_lim * h1) := mul_le_mul_of_nonneg_left h12 hCu_nn
    linarith
  calc sigma S
      ≤ (π * h1 + Cu * h1 ^ 2) / (4 * π) := hub
    _ ≤ ((π + Cu * g_lim) * h1) / (4 * π) := div_le_div_of_nonneg_right hquad h4pi.le
    _ = cUpTet g_lim * h1 := by unfold cUpTet; dsimp only [Cu, tm, denom]; field_simp [Real.pi_ne_zero]

theorem sigma_shifted_wedge_le_tet {g g_lim : ℝ} {n1 n2 x0 : E}
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hg_pos : 0 < g) (hg_le : g ≤ g_lim) (hg_lt : g_lim < 2 * √2 / 3)
    (hx0 : ‖x0‖ ≤ g) (hnot0 : inner ℝ x0 n1 ≤ 0 ∨ inner ℝ x0 n2 ≤ 0) :
    sigma { u : E | inner ℝ (u - x0) n1 ≤ 0 ∧ inner ℝ (u - x0) n2 ≤ 0 } ≤
      alphaTet + cUpTet g_lim * g := by
  have hcup_pos : 0 < cUpTet g_lim := by
    have hg_g : 0 < g_lim := lt_of_lt_of_le hg_pos hg_le
    have hg_lt1 : g_lim < 1 := by linarith [sqrt_two_lt]
    have hdenom_pos : 0 < 2 * √2 * Real.sqrt (1 - g_lim ^ 2) := by
      have : 0 < 1 - g_lim ^ 2 := by nlinarith
      positivity
    have htm_pos : 0 < g_lim / (2 * √2 * Real.sqrt (1 - g_lim ^ 2)) := div_pos hg_g hdenom_pos
    have hasin_nn : 0 ≤ Real.arcsin (g_lim / (2 * √2 * Real.sqrt (1 - g_lim ^ 2))) :=
      Real.arcsin_nonneg.mpr htm_pos.le
    unfold cUpTet; positivity
  have hcase : ∀ (m1 m2 : E), ‖m1‖ = 1 → ‖m2‖ = 1 → inner ℝ m1 m2 = -Real.cos thetaTet →
      inner ℝ x0 m2 ≤ 0 →
      sigma { u : E | inner ℝ (u - x0) m1 ≤ 0 ∧ inner ℝ (u - x0) m2 ≤ 0 } ≤
        alphaTet + cUpTet g_lim * g := by
    intro m1 m2 hm1 hm2 hdm hm2_le
    set h1 : ℝ := inner ℝ x0 m1
    rcases le_or_gt h1 0 with hh1 | hh1
    · have hsub : { u : E | inner ℝ (u - x0) m1 ≤ 0 ∧ inner ℝ (u - x0) m2 ≤ 0 } ⊆
          { u : E | inner ℝ u m1 ≤ 0 ∧ inner ℝ u m2 ≤ 0 } := by
        intro u ⟨hu1, hu2⟩; rw [inner_sub_left] at hu1 hu2; exact ⟨by linarith, by linarith⟩
      calc sigma { u : E | inner ℝ (u - x0) m1 ≤ 0 ∧ inner ℝ (u - x0) m2 ≤ 0 }
          ≤ sigma { u : E | inner ℝ u m1 ≤ 0 ∧ inner ℝ u m2 ≤ 0 } := sigma_mono hsub
        _ = alphaTet := sigma_centered_wedge_eq thetaTet_pos thetaTet_lt_pi hm1 hm2 hdm
        _ ≤ alphaTet + cUpTet g_lim * g := by nlinarith
    · have hh1_le_g : h1 ≤ g := by
        have := (abs_le.mp (abs_real_inner_le_norm x0 m1)).2; rw [hm1, mul_one] at this; linarith
      have hsub : { u : E | inner ℝ (u - x0) m1 ≤ 0 ∧ inner ℝ (u - x0) m2 ≤ 0 } ⊆
          { u : E | inner ℝ u m1 ≤ 0 ∧ inner ℝ u m2 ≤ 0 } ∪
          { u : E | 0 < inner ℝ u m1 ∧ inner ℝ u m1 ≤ h1 ∧ inner ℝ u m2 ≤ 0 } := by
        intro u ⟨hu1, hu2⟩; rw [inner_sub_left] at hu1 hu2
        rcases le_or_gt (inner ℝ u m1) 0 with h | h
        · exact Or.inl ⟨h, by linarith⟩
        · exact Or.inr ⟨h, by linarith, by linarith⟩
      calc sigma { u : E | inner ℝ (u - x0) m1 ≤ 0 ∧ inner ℝ (u - x0) m2 ≤ 0 }
          ≤ sigma ({ u : E | inner ℝ u m1 ≤ 0 ∧ inner ℝ u m2 ≤ 0 } ∪
              { u : E | 0 < inner ℝ u m1 ∧ inner ℝ u m1 ≤ h1 ∧ inner ℝ u m2 ≤ 0 }) := sigma_mono hsub
        _ ≤ sigma { u : E | inner ℝ u m1 ≤ 0 ∧ inner ℝ u m2 ≤ 0 } +
              sigma { u : E | 0 < inner ℝ u m1 ∧ inner ℝ u m1 ≤ h1 ∧ inner ℝ u m2 ≤ 0 } :=
            sigma_union_le _ _
        _ ≤ alphaTet + cUpTet g_lim * h1 := by
            rw [sigma_centered_wedge_eq thetaTet_pos thetaTet_lt_pi hm1 hm2 hdm]
            unfold alphaTet
            linarith [sigma_tet_pos_strip_le hm1 hm2 hdm hh1 (le_trans hh1_le_g hg_le) hg_lt]
        _ ≤ alphaTet + cUpTet g_lim * g := by nlinarith
  rcases hnot0 with h1 | h2
  · have hswap : { u : E | inner ℝ (u - x0) n1 ≤ 0 ∧ inner ℝ (u - x0) n2 ≤ 0 } =
        { u : E | inner ℝ (u - x0) n2 ≤ 0 ∧ inner ℝ (u - x0) n1 ≤ 0 } := by
      ext u; simp only [Set.mem_ofPred_eq, and_comm]
    rw [hswap]; exact hcase n2 n1 hn2 hn1 (by rw [real_inner_comm]; exact hdot) h1
  · exact hcase n1 n2 hn1 hn2 hdot h2


private lemma acute_wedge_side_proof {θ ρ A B a b : ℝ}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ π / 2) (hρ_pos : 0 < ρ)
    (hA : 0 ≤ A) (hB : 0 < B)
    (hAB : (ρ / Real.sin θ) ^ 2 ≤ A ^ 2 + B ^ 2)
    (hball : (a - A) ^ 2 + (b - B) ^ 2 < ρ ^ 2)
    (ha : a < 0) : 0 < b * Real.sin θ + a * Real.cos θ := by
  have hθpi : θ < π := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_half⟩
  by_contra hle; push Not at hle
  rcases le_or_gt (B * Real.cos θ) (A * Real.sin θ) with hcone | hfar
  · have hdot_le : (A * a + B * b) * Real.sin θ ≤ 0 := by
      have h1 : B * (b * Real.sin θ) ≤ B * (-a * Real.cos θ) := by nlinarith only [hB, hle]
      have h2 : a * (A * Real.sin θ - B * Real.cos θ) ≤ 0 := by nlinarith only [ha, hcone]
      linarith
    have hdot_le0 : A * a + B * b ≤ 0 := by nlinarith only [hdot_le, hsin_pos]
    have hsq_rho : ρ ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have : ρ ≤ ρ / Real.sin θ := (le_div_iff₀ hsin_pos).mpr (by nlinarith [Real.sin_le_one θ])
      nlinarith only [hAB, this, hρ_pos, div_pos hρ_pos hsin_pos]
    nlinarith only [hball, hdot_le0, hsq_rho, sq_nonneg a, sq_nonneg b]
  · have hproj_sq : ρ ^ 2 ≤ (B * Real.sin θ + A * Real.cos θ) ^ 2 := by
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hsin_sq_AB : ρ ^ 2 ≤ Real.sin θ ^ 2 * (A ^ 2 + B ^ 2) := by
        have : ρ ^ 2 = Real.sin θ ^ 2 * (ρ / Real.sin θ) ^ 2 := by field_simp [hsin_pos.ne']
        rw [this]; exact mul_le_mul_of_nonneg_left hAB (sq_nonneg _)
      have hdiff : (B * Real.sin θ + A * Real.cos θ) ^ 2 - Real.sin θ ^ 2 * (A ^ 2 + B ^ 2) =
          A * (A * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * B * Real.sin θ * Real.cos θ) := by ring
      have hinner_ge : 0 ≤ A * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * B * Real.sin θ * Real.cos θ := by
        have h1 : 2 * A * Real.sin θ ^ 2 ≤ 2 * B * Real.sin θ * Real.cos θ := by nlinarith only [hfar, hsin_pos]
        nlinarith only [h1, hsc1, hA]
      have hprod_nn : 0 ≤ A * (A * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * B * Real.sin θ * Real.cos θ) :=
        mul_nonneg hA hinner_ge
      linarith
    have hcs : ((B - b) * Real.sin θ + (A - a) * Real.cos θ) ^ 2 ≤ (a - A) ^ 2 + (b - B) ^ 2 := by
      have hsc1 := Real.sin_sq_add_cos_sq θ
      nlinarith only [hsc1, sq_nonneg ((B - b) * Real.cos θ - (A - a) * Real.sin θ)]
    have hge_proj : B * Real.sin θ + A * Real.cos θ ≤ (B - b) * Real.sin θ + (A - a) * Real.cos θ := by
      linarith
    have hproj_nn : 0 ≤ B * Real.sin θ + A * Real.cos θ := by positivity
    nlinarith only [hproj_sq, hcs, hge_proj, hproj_nn, hball]

theorem acute_wedge_pure_cap_of_dist_edge {θ ρ : ℝ} {n1 n2 xe p : E}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ π / 2)
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos θ)
    (hp_out : ¬ (inner ℝ (p - xe) n1 < 0 ∧ inner ℝ (p - xe) n2 < 0))
    (hdist_edge : ∀ z : E, inner ℝ (z - xe) n1 = 0 → inner ℝ (z - xe) n2 = 0 → ρ / Real.sin θ ≤ ‖p - z‖) :
    (∀ y ∈ Metric.ball p ρ, ¬ (inner ℝ (y - xe) n1 < 0 ∧ inner ℝ (y - xe) n2 < 0)) ∨
    (∀ y ∈ Metric.ball p ρ,
      (inner ℝ (y - xe) n1 < 0 ∧ inner ℝ (y - xe) n2 < 0) ↔ inner ℝ (y - xe) n1 < 0) ∨
    (∀ y ∈ Metric.ball p ρ,
      (inner ℝ (y - xe) n1 < 0 ∧ inner ℝ (y - xe) n2 < 0) ↔ inner ℝ (y - xe) n2 < 0) := by
  rcases le_or_gt ρ 0 with hρ0 | hρ_pos
  · left; intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_nonneg (y - p)]
  have hθpi : θ < π := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_half⟩
  have hsin_h : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_h : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcos_dbl : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  rcases exists_wedge_frame hθ0 hθpi hn1 hn2 hdot with ⟨R, hRn1, hRn2⟩
  let q : E := R (p - xe)
  let z0 : E := xe + R.symm !₂[0, 0, q 2]
  have hz0_1 : inner ℝ (z0 - xe) n1 = 0 := by
    have : z0 - xe = R.symm !₂[0, 0, q 2] := by dsimp only [z0]; abel
    rw [this, ← R.inner_map_map, R.apply_symm_apply, hRn1, inner_E_eq]; simp
  have hz0_2 : inner ℝ (z0 - xe) n2 = 0 := by
    have : z0 - xe = R.symm !₂[0, 0, q 2] := by dsimp only [z0]; abel
    rw [this, ← R.inner_map_map, R.apply_symm_apply, hRn2, inner_E_eq]; simp
  have hq_sq : (ρ / Real.sin θ) ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
    have hd := hdist_edge z0 hz0_1 hz0_2
    have hnorm : ‖p - z0‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      have : R (p - z0) = q - !₂[0, 0, q 2] := by
        dsimp only [z0, q]; rw [show p - (xe + R.symm !₂[0, 0, q 2]) = (p - xe) - R.symm !₂[0, 0, q 2] by abel,
          map_sub, R.apply_symm_apply]
      rw [← R.norm_map, this, norm_sq_E_eq]; simp
    nlinarith [hd, hnorm, norm_nonneg (p - z0), div_pos hρ_pos hsin_pos]
  have hq_sq_rho : ρ ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
    have : ρ ≤ ρ / Real.sin θ := le_div_iff₀ hsin_pos |>.mpr (by nlinarith [Real.sin_le_one θ])
    nlinarith [hq_sq, div_pos hρ_pos hsin_pos]
  have hball_2d : ∀ y ∈ Metric.ball p ρ,
      ((R (y - xe)) 0 - q 0) ^ 2 + ((R (y - xe)) 1 - q 1) ^ 2 < ρ ^ 2 := by
    intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff : R (y - p) = R (y - xe) - q := by
      dsimp only [q]; rw [show y - p = (y - xe) - (p - xe) by abel, map_sub]
    have hsq : ‖R (y - xe) - q‖ ^ 2 < ρ ^ 2 := by rw [← hdiff, R.norm_map]; nlinarith [norm_nonneg (y - p)]
    rw [norm_sq_E_eq] at hsq; simp only [PiLp.sub_apply] at hsq
    nlinarith only [hsq, sq_nonneg ((R (y - xe)) 2 - q 2)]
  have hcoord1 : ∀ x : E, inner ℝ (x - xe) n1 =
      -(R (x - xe)) 0 * Real.sin (θ / 2) + (R (x - xe)) 1 * Real.cos (θ / 2) := fun x => by
    rw [← R.inner_map_map, hRn1, inner_E_eq]; simp; ring
  have hcoord2 : ∀ x : E, inner ℝ (x - xe) n2 =
      -(R (x - xe)) 0 * Real.sin (θ / 2) - (R (x - xe)) 1 * Real.cos (θ / 2) := fun x => by
    rw [← R.inner_map_map, hRn2, inner_E_eq]; simp; ring
  have hq_out : q 0 * Real.sin (θ / 2) ≤ |q 1| * Real.cos (θ / 2) := by
    rw [hcoord1, hcoord2] at hp_out; simp only [not_and_or, not_lt] at hp_out
    rcases hp_out with h1 | h2
    · have := le_abs_self (q 1); nlinarith only [h1, this, hcos_h]
    · have := neg_le_abs (q 1); nlinarith only [h2, this, hcos_h]
  rcases le_or_gt 0 (q 1) with hq1 | hq1
  · rw [abs_of_nonneg hq1] at hq_out
    set A : ℝ := -q 0 * Real.sin (θ / 2) + q 1 * Real.cos (θ / 2)
    set B : ℝ := q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2)
    have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
    have hAB_sq : A ^ 2 + B ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      dsimp only [A, B]
      calc (-q 0 * Real.sin (θ / 2) + q 1 * Real.cos (θ / 2)) ^ 2 +
            (q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2)) ^ 2
          = (q 0 ^ 2 + q 1 ^ 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
        _ = q 0 ^ 2 + q 1 ^ 2 := by rw [hsc, mul_one]
    rcases le_or_gt B 0 with hback | hside
    · left; intro y hy ⟨hy1, hy2⟩
      have h2d := hball_2d y hy
      rw [hcoord1] at hy1; rw [hcoord2] at hy2
      set vx := (R (y - xe)) 0; set vy := (R (y - xe)) 1
      have hdot_pos : 0 < q 0 * vx + q 1 * vy := by nlinarith only [h2d, hq_sq_rho, sq_nonneg vx, sq_nonneg vy]
      have h1 : vy * Real.cos (θ / 2) < vx * Real.sin (θ / 2) := by linarith
      have h2 : -vy * Real.cos (θ / 2) < vx * Real.sin (θ / 2) := by linarith
      have hvx_pos : 0 < vx := by nlinarith only [h1, h2, hsin_h]
      have hle0 : (q 0 * vx + q 1 * vy) * Real.cos (θ / 2) ≤ 0 := by
        dsimp only [B] at hback
        have ha : q 0 * Real.cos (θ / 2) * vx ≤ -(q 1 * Real.sin (θ / 2)) * vx := by nlinarith only [hback, hvx_pos]
        have hb : q 1 * (vy * Real.cos (θ / 2)) ≤ q 1 * (vx * Real.sin (θ / 2)) := by nlinarith only [h1, hq1]
        linarith
      nlinarith only [hle0, hdot_pos, hcos_h]
    · right; left; intro y hy
      refine ⟨fun h => h.1, fun hy1 => ⟨hy1, ?_⟩⟩
      rw [hcoord1] at hy1; rw [hcoord2]
      set vx := (R (y - xe)) 0; set vy := (R (y - xe)) 1
      set a : ℝ := -vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2)
      set b : ℝ := vx * Real.cos (θ / 2) + vy * Real.sin (θ / 2)
      have hdist_ab : (a - A) ^ 2 + (b - B) ^ 2 = (vx - q 0) ^ 2 + (vy - q 1) ^ 2 := by
        dsimp only [a, b, A, B]
        calc ((-vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2)) - (-q 0 * Real.sin (θ / 2) + q 1 * Real.cos (θ / 2))) ^ 2 +
              ((vx * Real.cos (θ / 2) + vy * Real.sin (θ / 2)) - (q 0 * Real.cos (θ / 2) + q 1 * Real.sin (θ / 2))) ^ 2
            = ((vx - q 0) ^ 2 + (vy - q 1) ^ 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
          _ = (vx - q 0) ^ 2 + (vy - q 1) ^ 2 := by rw [hsc, mul_one]
      have hpos := acute_wedge_side_proof hθ0 hθ_half hρ_pos hA_nn hside (hAB_sq ▸ hq_sq) (hdist_ab ▸ hball_2d y hy) hy1
      have hrel : b * Real.sin θ + a * Real.cos θ = vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2) := by
        dsimp only [a, b]; rw [hsin_dbl, hcos_dbl]
        calc (vx * Real.cos (θ / 2) + vy * Real.sin (θ / 2)) * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) +
              (-vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2)) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2)
            = (vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2)) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
          _ = vx * Real.sin (θ / 2) + vy * Real.cos (θ / 2) := by rw [hsc, mul_one]
      linarith
  · rw [abs_of_neg hq1] at hq_out
    set A : ℝ := -q 0 * Real.sin (θ / 2) - q 1 * Real.cos (θ / 2)
    set B : ℝ := q 0 * Real.cos (θ / 2) - q 1 * Real.sin (θ / 2)
    have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
    have hAB_sq : A ^ 2 + B ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      dsimp only [A, B]
      calc (-q 0 * Real.sin (θ / 2) - q 1 * Real.cos (θ / 2)) ^ 2 +
            (q 0 * Real.cos (θ / 2) - q 1 * Real.sin (θ / 2)) ^ 2
          = (q 0 ^ 2 + q 1 ^ 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
        _ = q 0 ^ 2 + q 1 ^ 2 := by rw [hsc, mul_one]
    rcases le_or_gt B 0 with hback | hside
    · left; intro y hy ⟨hy1, hy2⟩
      have h2d := hball_2d y hy
      rw [hcoord1] at hy1; rw [hcoord2] at hy2
      set vx := (R (y - xe)) 0; set vy := (R (y - xe)) 1
      have hdot_pos : 0 < q 0 * vx + q 1 * vy := by nlinarith only [h2d, hq_sq_rho, sq_nonneg vx, sq_nonneg vy]
      have h1 : vy * Real.cos (θ / 2) < vx * Real.sin (θ / 2) := by linarith
      have h2 : -vy * Real.cos (θ / 2) < vx * Real.sin (θ / 2) := by linarith
      have hvx_pos : 0 < vx := by nlinarith only [h1, h2, hsin_h]
      have hle0 : (q 0 * vx + q 1 * vy) * Real.cos (θ / 2) ≤ 0 := by
        dsimp only [B] at hback
        have ha : q 0 * Real.cos (θ / 2) * vx ≤ (q 1 * Real.sin (θ / 2)) * vx := by nlinarith only [hback, hvx_pos]
        have hb : (-q 1) * ((-vy) * Real.cos (θ / 2)) ≤ (-q 1) * (vx * Real.sin (θ / 2)) := by nlinarith only [h2, hq1]
        linarith
      nlinarith only [hle0, hdot_pos, hcos_h]
    · right; right; intro y hy
      refine ⟨fun h => h.2, fun hy2 => ⟨?_, hy2⟩⟩
      rw [hcoord2] at hy2; rw [hcoord1]
      set vx := (R (y - xe)) 0; set vy := (R (y - xe)) 1
      set a : ℝ := -vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2)
      set b : ℝ := vx * Real.cos (θ / 2) - vy * Real.sin (θ / 2)
      have hdist_ab : (a - A) ^ 2 + (b - B) ^ 2 = (vx - q 0) ^ 2 + (vy - q 1) ^ 2 := by
        dsimp only [a, b, A, B]
        calc ((-vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2)) - (-q 0 * Real.sin (θ / 2) - q 1 * Real.cos (θ / 2))) ^ 2 +
              ((vx * Real.cos (θ / 2) - vy * Real.sin (θ / 2)) - (q 0 * Real.cos (θ / 2) - q 1 * Real.sin (θ / 2))) ^ 2
            = ((vx - q 0) ^ 2 + (vy - q 1) ^ 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
          _ = (vx - q 0) ^ 2 + (vy - q 1) ^ 2 := by rw [hsc, mul_one]
      have hpos := acute_wedge_side_proof hθ0 hθ_half hρ_pos hA_nn hside (hAB_sq ▸ hq_sq) (hdist_ab ▸ hball_2d y hy) hy2
      have hrel : b * Real.sin θ + a * Real.cos θ = vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2) := by
        dsimp only [a, b]; rw [hsin_dbl, hcos_dbl]
        calc (vx * Real.cos (θ / 2) - vy * Real.sin (θ / 2)) * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) +
              (-vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2)) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2)
            = (vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2)) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
          _ = vx * Real.sin (θ / 2) - vy * Real.cos (θ / 2) := by rw [hsc, mul_one]
      linarith

end TetrahedronPacking
