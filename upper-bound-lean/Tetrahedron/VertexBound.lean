module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.Geom
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory
open scoped ENNReal BigOperators


def intCvTet : Set E :=
  { u : E | inner ℝ u (tetFaceNormal 1) < 0 ∧
            inner ℝ u (tetFaceNormal 2) < 0 ∧
            inner ℝ u (tetFaceNormal 3) < 0 }

lemma measurableSet_intCvTet : MeasurableSet intCvTet := by
  unfold intCvTet
  exact (isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E => tetFaceNormal 1))
    (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
    ((isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E => tetFaceNormal 2))
      (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
      (isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E => tetFaceNormal 3))
        (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet)

private lemma sigma_greatCircle_eq_zero {n : E} (hn : ‖n‖ = 1) :
    sigma { u : E | inner ℝ u n = 0 } = 0 := by
  let P : Set E := { u : E | 0 < inner ℝ u n }
  let N : Set E := { u : E | 0 < inner ℝ u (-n) }
  let Z : Set E := { u : E | inner ℝ u n = 0 }
  have hP : sigma P = 1 / 2 := by
    have := sigma_cap_inner_gt hn (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hN : sigma N = 1 / 2 := by
    have hn' : ‖-n‖ = 1 := by rw [norm_neg]; exact hn
    have := sigma_cap_inner_gt hn' (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hmP : MeasurableSet P := (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmN : MeasurableSet N := (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmZ : MeasurableSet Z := (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hsum := sigma_sum_le_one (Finset.univ : Finset (Fin 3))
    (fun k => match k with | 0 => P | 1 => N | 2 => Z)
    (fun k _ => by fin_cases k <;> assumption)
    (by
      intro i _ j _ hij; change Disjoint _ _
      rw [Set.disjoint_left]; intro u ⟨hu1, _⟩ ⟨hu2, _⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | (simp only [P, N, Z, Set.mem_ofPred_eq, inner_neg_right] at hu1 hu2; linarith))
  rw [Fin.sum_univ_three] at hsum
  have hnn : 0 ≤ sigma Z := by unfold sigma; positivity
  linarith

theorem sigma_intCvTet_ge : omegaVTet ≤ sigma intCvTet := by
  let H1 : Set E := { u : E | inner ℝ u (tetFaceNormal 1) < 0 }
  let H2 : Set E := { u : E | inner ℝ u (tetFaceNormal 2) < 0 }
  let H3 : Set E := { u : E | inner ℝ u (tetFaceNormal 3) < 0 }
  have hmH : ∀ k : Fin 4, MeasurableSet { u : E | inner ℝ u (tetFaceNormal k) < 0 } := fun k =>
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH_sig : ∀ k : Fin 4, sigma { u : E | inner ℝ u (tetFaceNormal k) < 0 } = 1 / 2 := by
    intro k
    have heq : { u : E | inner ℝ u (tetFaceNormal k) < 0 } = { u : E | 0 < inner ℝ u (-tetFaceNormal k) } := by
      ext u; simp [inner_neg_right]
    rw [heq]
    have hn : ‖-tetFaceNormal k‖ = 1 := by rw [norm_neg]; exact tetFaceNormal_norm k
    have := sigma_cap_inner_gt hn (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hW_sig : ∀ i j : Fin 4, i ≠ j →
      sigma ({ u : E | inner ℝ u (tetFaceNormal i) < 0 } ∩ { u : E | inner ℝ u (tetFaceNormal j) < 0 }) = alphaTet := by
    intro i j hne
    exact sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi
      (tetFaceNormal_norm i) (tetFaceNormal_norm j) (tetFaceNormal_inner_ne hne)
  have h12 := sigma_union_add_inter (A := H1) (hmH 2)
  rw [hH_sig 1, hH_sig 2, hW_sig 1 2 (by decide)] at h12
  have h123 := sigma_union_add_inter (A := H1 ∪ H2) (hmH 3)
  rw [hH_sig 3] at h123
  have hinter_dist : (H1 ∪ H2) ∩ H3 = (H1 ∩ H3) ∪ (H2 ∩ H3) := Set.union_inter_distrib_right H1 H2 H3
  have h13_23 := sigma_union_add_inter (A := H1 ∩ H3) ((hmH 2).inter (hmH 3))
  rw [hW_sig 1 3 (by decide), hW_sig 2 3 (by decide)] at h13_23
  have htriple : (H1 ∩ H3) ∩ (H2 ∩ H3) = intCvTet := by
    ext u; simp only [H1, H2, H3, intCvTet, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [htriple] at h13_23
  rw [hinter_dist] at h123
  let negC : Set E := LinearIsometryEquiv.neg ℝ (E := E) ⁻¹' intCvTet
  have hnegC_sig : sigma negC = sigma intCvTet := sigma_preimage_isometry (LinearIsometryEquiv.neg ℝ) intCvTet
  let Z1 : Set E := { u : E | inner ℝ u (tetFaceNormal 1) = 0 }
  let Z2 : Set E := { u : E | inner ℝ u (tetFaceNormal 2) = 0 }
  let Z3 : Set E := { u : E | inner ℝ u (tetFaceNormal 3) = 0 }
  have hcov : (Set.univ : Set E) ⊆ ((H1 ∪ H2) ∪ H3) ∪ (negC ∪ (Z1 ∪ (Z2 ∪ Z3))) := by
    intro u _
    by_cases h1 : inner ℝ u (tetFaceNormal 1) < 0
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : inner ℝ u (tetFaceNormal 2) < 0
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : inner ℝ u (tetFaceNormal 3) < 0
        · exact Or.inl (Or.inr h3)
        · push Not at h1 h2 h3
          rcases eq_or_lt_of_le h1 with e1 | p1
          · exact Or.inr (Or.inr (Or.inl e1.symm))
          · rcases eq_or_lt_of_le h2 with e2 | p2
            · exact Or.inr (Or.inr (Or.inr (Or.inl e2.symm)))
            · rcases eq_or_lt_of_le h3 with e3 | p3
              · exact Or.inr (Or.inr (Or.inr (Or.inr e3.symm)))
              · refine Or.inr (Or.inl ?_)
                change inner ℝ (-u) (tetFaceNormal 1) < 0 ∧
                  inner ℝ (-u) (tetFaceNormal 2) < 0 ∧
                  inner ℝ (-u) (tetFaceNormal 3) < 0
                simp only [inner_neg_left]
                exact ⟨by linarith, by linarith, by linarith⟩
  have hcov_le : (1 : ℝ) ≤ sigma ((H1 ∪ H2) ∪ H3) + sigma intCvTet := by
    have h1 := sigma_mono hcov
    rw [sigma_univ] at h1
    have h2 : sigma (((H1 ∪ H2) ∪ H3) ∪ (negC ∪ (Z1 ∪ (Z2 ∪ Z3)))) ≤
        sigma ((H1 ∪ H2) ∪ H3) + (sigma negC + (sigma Z1 + (sigma Z2 + sigma Z3))) := by
      calc sigma _
          ≤ sigma ((H1 ∪ H2) ∪ H3) + sigma (negC ∪ (Z1 ∪ (Z2 ∪ Z3))) := sigma_union_le _ _
        _ ≤ sigma ((H1 ∪ H2) ∪ H3) + (sigma negC + sigma (Z1 ∪ (Z2 ∪ Z3))) :=
            add_le_add le_rfl (sigma_union_le _ _)
        _ ≤ sigma ((H1 ∪ H2) ∪ H3) + (sigma negC + (sigma Z1 + sigma (Z2 ∪ Z3))) :=
            add_le_add le_rfl (add_le_add le_rfl (sigma_union_le _ _))
        _ ≤ sigma ((H1 ∪ H2) ∪ H3) + (sigma negC + (sigma Z1 + (sigma Z2 + sigma Z3))) :=
            add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (sigma_union_le _ _)))
    rw [hnegC_sig, sigma_greatCircle_eq_zero (tetFaceNormal_norm 1),
      sigma_greatCircle_eq_zero (tetFaceNormal_norm 2),
      sigma_greatCircle_eq_zero (tetFaceNormal_norm 3)] at h2
    linarith
  rw [omegaVTet_eq]; linarith


private lemma sigma_tetVertex_slice_le {δ : ℝ} (hδ0 : 0 ≤ δ) :
    sigma { u : E | u ∈ intCvTet ∧ -δ ≤ inner ℝ u (tetFaceNormal 1) ∧
      inner ℝ u (tetFaceNormal 1) < 0 } ≤ δ / 12 := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · have hemp : { u : E | u ∈ intCvTet ∧ -(0 : ℝ) ≤ inner ℝ u (tetFaceNormal 1) ∧
        inner ℝ u (tetFaceNormal 1) < 0 } = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, neg_zero, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _ h; exact h
    rw [hemp]; unfold sigma
    have : unitCone ∅ = ∅ := by ext y; simp [unitCone]
    simp [this]
  let e0 : E := !₂[2 / √6, 1 / √6, 1 / √6]
  let e1 : E := !₂[0, -(1 / √2), 1 / √2]
  let e2 : E := tetFaceNormal 1
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
  have h_s23 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [norm_sq_E_eq]; simp [e0, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    nlinarith [norm_nonneg e0]
  have he1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [norm_sq_E_eq]; simp [e1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg e1]
  have he2 : ‖e2‖ = 1 := tetFaceNormal_norm 1
  have h01 : inner ℝ e0 e1 = 0 := by rw [inner_E_eq]; simp [e0, e1]
  have h02 : inner ℝ e0 e2 = 0 := by rw [inner_E_eq]; simp [e0, e2, tetFaceNormal]; ring
  have h12 : inner ℝ e1 e2 = 0 := by rw [inner_E_eq]; simp [e1, e2, tetFaceNormal]
  let R : E ≃ₗᵢ[ℝ] E := isometryOfFrame e0 e1 e2 he0 he1 he2 h01 h02 h12
  have hRn1 : R e2 = !₂[0, 0, 1] := by
    have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 he2 h01 h02 h12 e2
    ext i; fin_cases i
    · change (R e2) 0 = 0; rw [hc.1, real_inner_comm]; exact h02
    · change (R e2) 1 = 0; rw [hc.2.1, real_inner_comm]; exact h12
    · change (R e2) 2 = 1; rw [hc.2.2, real_inner_self_eq_norm_sq, he2]; norm_num
  have hRn2 : R (tetFaceNormal 2) = !₂[√2 / 3, √6 / 3, -(1 / 3)] := by
    have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 he2 h01 h02 h12 (tetFaceNormal 2)
    have hsq36 : √3 * √6 = 3 * √2 := by
      calc √3 * √6 = √3 * (√2 * √3) := by rw [← h_s23]
        _ = √2 * (√3 * √3) := by ring
        _ = 3 * √2 := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    have hsq236 : √2 * √3 * √6 = 6 := by rw [h_s23, Real.mul_self_sqrt (by norm_num)]
    ext i; fin_cases i
    · change (R _) 0 = √2 / 3; rw [hc.1, inner_E_eq]; simp [e0, tetFaceNormal]
      field_simp [hs3.ne', hs6.ne']; rw [hsq36]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · change (R _) 1 = √6 / 3; rw [hc.2.1, inner_E_eq]; simp [e1, tetFaceNormal]
      field_simp [hs2.ne', hs3.ne']
      calc (1 + 1 : ℝ) * 3 = 6 := by norm_num
        _ = √2 * √3 * √6 := hsq236.symm
        _ = √3 * √2 * √6 := by ring
    · change (R _) 2 = -(1 / 3); rw [hc.2.2, inner_E_eq]; simp [e2, tetFaceNormal]
      have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs3.ne']; linarith
  have hRn3 : R (tetFaceNormal 3) = !₂[√2 / 3, -(√6 / 3), -(1 / 3)] := by
    have hc := isometryOfFrame_apply_coords e0 e1 e2 he0 he1 he2 h01 h02 h12 (tetFaceNormal 3)
    have hsq36 : √3 * √6 = 3 * √2 := by
      calc √3 * √6 = √3 * (√2 * √3) := by rw [← h_s23]
        _ = √2 * (√3 * √3) := by ring
        _ = 3 * √2 := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    have hsq236 : √2 * √3 * √6 = 6 := by rw [h_s23, Real.mul_self_sqrt (by norm_num)]
    ext i; fin_cases i
    · change (R _) 0 = √2 / 3; rw [hc.1, inner_E_eq]; simp [e0, tetFaceNormal]
      field_simp [hs3.ne', hs6.ne']; rw [hsq36]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · change (R _) 1 = -(√6 / 3); rw [hc.2.1, inner_E_eq]; simp [e1, tetFaceNormal]
      field_simp [hs2.ne', hs3.ne']
      calc (-1 + -1 : ℝ) * 3 = -6 := by norm_num
        _ = -(√2 * √3 * √6) := by rw [hsq236]
        _ = -(√3 * √2 * √6) := by ring
    · change (R _) 2 = -(1 / 3); rw [hc.2.2, inner_E_eq]; simp [e2, tetFaceNormal]
      have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs3.ne']; linarith
  let S : Set E := { v : E | -δ ≤ v 2 ∧ v 2 < 0 ∧
    (√2 / 3) * v 0 + (√6 / 3) * v 1 - (1 / 3) * v 2 < 0 ∧
    (√2 / 3) * v 0 - (√6 / 3) * v 1 - (1 / 3) * v 2 < 0 }
  have hmS : MeasurableSet S :=
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 2).measurable).inter
      ((measurableSet_lt (PiLp.continuous_apply 2 _ 2).measurable measurable_const).inter
        ((measurableSet_lt (((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).sub
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).measurable measurable_const).inter
          (measurableSet_lt (((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).sub
            (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).measurable measurable_const)))
  have hsub_pre : { u : E | u ∈ intCvTet ∧ -δ ≤ inner ℝ u e2 ∧ inner ℝ u e2 < 0 } ⊆ R ⁻¹' S := by
    intro u ⟨⟨_, hu2, hu3⟩, h1, h2⟩
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
    have hv2 : (R u) 2 = inner ℝ u e2 := by rw [← R.inner_map_map, hRn1, inner_E_eq]; simp
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have := R.inner_map_map u (tetFaceNormal 2)
      rw [hRn2, inner_E_eq] at this; simp at this; ring_nf at this ⊢; linarith
    · have := R.inner_map_map u (tetFaceNormal 3)
      rw [hRn3, inner_E_eq] at this; simp at this; ring_nf at this ⊢; linarith
  have hle_S : sigma { u : E | u ∈ intCvTet ∧ -δ ≤ inner ℝ u e2 ∧ inner ℝ u e2 < 0 } ≤ sigma S := by
    rw [← sigma_preimage_isometry R S]; exact sigma_mono hsub_pre
  let g_ub : ℝ → ℝ := Set.indicator (Set.Ico (-δ) 0) (fun _ => π / 3)
  have hg_int : IntegrableOn g_ub (Set.Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ico
  have hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g_ub z := fun z _ => by
    dsimp only [g_ub]; by_cases hz : z ∈ Set.Ico (-δ) 0
    · rw [Set.indicator_of_mem hz]; positivity
    · rw [Set.indicator_of_notMem hz]
  have hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≤
        ENNReal.ofReal (g_ub z) := by
    intro z hz
    by_cases hzc : z ∈ Set.Ico (-δ) 0
    · rw [show g_ub z = π / 3 from Set.indicator_of_mem hzc (fun _ => π / 3)]
      have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
      have hsub_phi : { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S } ⊆
          Set.Ioo (-π) (-(5 * π / 6)) ∪ Set.Ioo (5 * π / 6) π := by
        rintro φ ⟨⟨hφ1, hφ2⟩, _, hz_neg, h2, h3⟩
        set r : ℝ := Real.sqrt (1 - z ^ 2)
        simp only [spherePt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h3
        change (√2 / 3) * (r * Real.cos φ) + (√6 / 3) * (r * Real.sin φ) - (1 / 3) * z < 0 at h2
        change (√2 / 3) * (r * Real.cos φ) - (√6 / 3) * (r * Real.sin φ) - (1 / 3) * z < 0 at h3
        have hcos_sub : Real.cos (φ - π / 3) < 0 := by
          have hrew : Real.cos (φ - π / 3) = (1 / 2) * Real.cos φ + (√3 / 2) * Real.sin φ := by
            rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
          have hmul : (2 * √2 / 3 * r) * Real.cos (φ - π / 3) =
              (√2 / 3) * (r * Real.cos φ) + (√6 / 3) * (r * Real.sin φ) := by
            rw [hrew, ← h_s23]; ring
          have hlt : (2 * √2 / 3 * r) * Real.cos (φ - π / 3) < 0 := by linarith [hzc.2]
          nlinarith [show 0 < 2 * √2 / 3 * r by positivity]
        have hcos_add : Real.cos (φ + π / 3) < 0 := by
          have hrew : Real.cos (φ + π / 3) = (1 / 2) * Real.cos φ - (√3 / 2) * Real.sin φ := by
            rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
          have hmul : (2 * √2 / 3 * r) * Real.cos (φ + π / 3) =
              (√2 / 3) * (r * Real.cos φ) - (√6 / 3) * (r * Real.sin φ) := by
            rw [hrew, ← h_s23]; ring
          have hlt : (2 * √2 / 3 * r) * Real.cos (φ + π / 3) < 0 := by linarith [hzc.2]
          nlinarith [show 0 < 2 * √2 / 3 * r by positivity]
        have habs : 5 * π / 6 < |φ| := by
          by_contra hle; push Not at hle
          rcases le_or_gt 0 φ with hφ0 | hφ0
          · rw [abs_of_nonneg hφ0] at hle
            have : |φ - π / 3| ≤ π / 2 := abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            have hnn := Real.cos_nonneg_of_mem_Icc (abs_le.mp this)
            linarith
          · rw [abs_of_neg hφ0] at hle
            have : |φ + π / 3| ≤ π / 2 := abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            have hnn := Real.cos_nonneg_of_mem_Icc (abs_le.mp this)
            linarith
        rcases le_or_gt 0 φ with hφ0 | hφ0
        · rw [abs_of_nonneg hφ0] at habs; exact Or.inr ⟨habs, hφ2⟩
        · rw [abs_of_neg hφ0] at habs; exact Or.inl ⟨hφ1, by linarith⟩
      have hm_phi : MeasurableSet { φ : ℝ | spherePt z φ ∈ S } :=
        hmS.preimage (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
      have h1 : (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
          volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S }) := by
        have heq : (fun φ => Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
            Set.indicator { φ : ℝ | spherePt z φ ∈ S } (fun _ => (1 : ℝ≥0∞)) := by ext φ; simp [Set.indicator]
        rw [heq, setLIntegral_indicator hm_phi, setLIntegral_const, one_mul]
        congr 1; ext φ; simp [Set.mem_inter_iff, and_comm]
      rw [h1]
      calc volume ({ φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ S })
          ≤ volume (Set.Ioo (-π) (-(5 * π / 6)) ∪ Set.Ioo (5 * π / 6) π) := measure_mono hsub_phi
        _ ≤ volume (Set.Ioo (-π) (-(5 * π / 6))) + volume (Set.Ioo (5 * π / 6) π) := measure_union_le _ _
        _ = ENNReal.ofReal (π / 3) := by
            rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
            congr 1; ring
    · rw [show g_ub z = 0 from Set.indicator_of_notMem hzc (fun _ => π / 3), ENNReal.ofReal_zero]
      have h0 : ∀ φ ∈ Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) = 0 := fun φ _ =>
        Set.indicator_of_notMem (s := S) (fun hm => hzc ⟨hm.1, hm.2.1⟩) _
      rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
  have hub := sigma_le_of_inner_ub hmS hg_int hg_nn hslice
  have hint_le : ∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z ≤ δ * (π / 3) := by
    dsimp only [g_ub]
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : (volume (Set.Ico (-δ) 0 ∩ Set.Ioo (-1 : ℝ) 1)).toReal ≤ δ := by
      have hsub : volume (Set.Ico (-δ) 0 ∩ Set.Ioo (-1 : ℝ) 1) ≤ volume (Set.Ico (-δ) 0) :=
        measure_mono Set.inter_subset_left
      rw [Real.volume_Ico] at hsub
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      rw [ENNReal.toReal_ofReal (by linarith)] at h1; linarith
    exact mul_le_mul_of_nonneg_right hvol (by positivity)
  have h4pi : 0 < 4 * π := by positivity
  calc sigma { u : E | u ∈ intCvTet ∧ -δ ≤ inner ℝ u e2 ∧ inner ℝ u e2 < 0 }
      ≤ sigma S := hle_S
    _ ≤ (∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z) / (4 * π) := hub
    _ ≤ (δ * (π / 3)) / (4 * π) := div_le_div_of_nonneg_right hint_le h4pi.le
    _ = δ / 12 := by field_simp [Real.pi_ne_zero]; ring

private lemma sigma_intCvTet_shifted_ge {d : E} (hd : ‖d‖ < RvParam / RtParam) :
    (3858 : ℝ) / 100000 ≤ sigma { u : E | u + d ∈ intCvTet } := by
  let n : Fin 3 → E
    | 0 => tetFaceNormal 1
    | 1 => tetFaceNormal 2
    | 2 => tetFaceNormal 3
  let δ : Fin 3 → ℝ := fun k => max 0 (inner ℝ d (n k))
  have hslice_k : ∀ k : Fin 3,
      sigma { u : E | u ∈ intCvTet ∧ -(δ k) ≤ inner ℝ u (n k) ∧ inner ℝ u (n k) < 0 } ≤ δ k / 12 := by
    intro k
    have hsym : ∃ Q : E ≃ₗᵢ[ℝ] E, (∀ u, Q u ∈ intCvTet ↔ u ∈ intCvTet) ∧ Q (n k) = tetFaceNormal 1 := by
      fin_cases k
      · exact ⟨LinearIsometryEquiv.refl ℝ E, fun _ => Iff.rfl, rfl⟩
      · refine ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 1), ?_, ?_⟩
        · intro u; simp only [intCvTet, Set.mem_ofPred_eq, inner_E_eq, tetFaceNormal, mkSignedPerm_apply,
            Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
          norm_num; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
        · ext i; fin_cases i <;> simp [n, tetFaceNormal, mkSignedPerm_apply, Equiv.swap_apply_def]
      · refine ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 2), ?_, ?_⟩
        · intro u; simp only [intCvTet, Set.mem_ofPred_eq, inner_E_eq, tetFaceNormal, mkSignedPerm_apply,
            Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
          norm_num; constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
        · ext i; fin_cases i <;> simp [n, tetFaceNormal, mkSignedPerm_apply, Equiv.swap_apply_def]
    rcases hsym with ⟨Q, hQC, hQn⟩
    have hpre : { u : E | u ∈ intCvTet ∧ -(δ k) ≤ inner ℝ u (n k) ∧ inner ℝ u (n k) < 0 } =
        Q ⁻¹' { v : E | v ∈ intCvTet ∧ -(δ k) ≤ inner ℝ v (tetFaceNormal 1) ∧
          inner ℝ v (tetFaceNormal 1) < 0 } := by
      ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hQC, ← Q.inner_map_map u (n k), hQn]
    rw [hpre, sigma_preimage_isometry]
    exact sigma_tetVertex_slice_le (le_max_left _ _)
  have hcover : intCvTet ⊆ { u : E | u + d ∈ intCvTet } ∪
      ({ u : E | u ∈ intCvTet ∧ -(δ 0) ≤ inner ℝ u (n 0) ∧ inner ℝ u (n 0) < 0 } ∪
       ({ u : E | u ∈ intCvTet ∧ -(δ 1) ≤ inner ℝ u (n 1) ∧ inner ℝ u (n 1) < 0 } ∪
        { u : E | u ∈ intCvTet ∧ -(δ 2) ≤ inner ℝ u (n 2) ∧ inner ℝ u (n 2) < 0 })) := by
    intro u hu
    by_cases hud : u + d ∈ intCvTet
    · exact Or.inl hud
    · right
      rcases hu with ⟨hu0, hu1, hu2⟩
      simp only [intCvTet, Set.mem_ofPred_eq, inner_add_left, not_and, not_lt] at hud
      by_cases h0 : inner ℝ u (n 0) + inner ℝ d (n 0) < 0
      · by_cases h1 : inner ℝ u (n 1) + inner ℝ d (n 1) < 0
        · have h2 : 0 ≤ inner ℝ u (n 2) + inner ℝ d (n 2) := hud h0 h1
          exact Or.inr (Or.inr ⟨⟨hu0, hu1, hu2⟩, by dsimp only [δ]; linarith [le_max_right (0 : ℝ) (inner ℝ d (n 2))], hu2⟩)
        · push Not at h1
          exact Or.inr (Or.inl ⟨⟨hu0, hu1, hu2⟩, by dsimp only [δ]; linarith [le_max_right (0 : ℝ) (inner ℝ d (n 1))], hu1⟩)
      · push Not at h0
        exact Or.inl ⟨⟨hu0, hu1, hu2⟩, by dsimp only [δ]; linarith [le_max_right (0 : ℝ) (inner ℝ d (n 0))], hu0⟩
  have hsig_diff : sigma intCvTet ≤ sigma { u : E | u + d ∈ intCvTet } + (δ 0 + δ 1 + δ 2) / 12 := by
    have hcov : sigma intCvTet ≤ sigma { u : E | u + d ∈ intCvTet } +
        (sigma { u : E | u ∈ intCvTet ∧ -(δ 0) ≤ inner ℝ u (n 0) ∧ inner ℝ u (n 0) < 0 } +
         (sigma { u : E | u ∈ intCvTet ∧ -(δ 1) ≤ inner ℝ u (n 1) ∧ inner ℝ u (n 1) < 0 } +
          sigma { u : E | u ∈ intCvTet ∧ -(δ 2) ≤ inner ℝ u (n 2) ∧ inner ℝ u (n 2) < 0 })) := by
      calc sigma intCvTet
          ≤ sigma _ := sigma_mono hcover
        _ ≤ sigma { u : E | u + d ∈ intCvTet } + sigma _ := sigma_union_le _ _
        _ ≤ sigma { u : E | u + d ∈ intCvTet } + (sigma _ + sigma _) :=
            add_le_add le_rfl (sigma_union_le _ _)
        _ ≤ sigma { u : E | u + d ∈ intCvTet } + (sigma _ + (sigma _ + sigma _)) :=
            add_le_add le_rfl (add_le_add le_rfl (sigma_union_le _ _))
    linarith [hcov, hslice_k 0, hslice_k 1, hslice_k 2]
  have hsum_lin : δ 0 + δ 1 + δ 2 ≤ (2 / √3) * ‖d‖ := by
    have hpair : ∀ i j : Fin 3, i ≠ j → ‖n i + n j‖ ≤ 2 / √3 := by
      intro i j hne
      have hsq : ‖n i + n j‖ ^ 2 = (2 / √3) ^ 2 := by
        rw [norm_add_sq_real, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hi : ‖n i‖ = 1 := by fin_cases i <;> exact tetFaceNormal_norm _
        have hj : ‖n j‖ = 1 := by fin_cases j <;> exact tetFaceNormal_norm _
        have hij : inner ℝ (n i) (n j) = -(1 / 3 : ℝ) := by
          fin_cases i <;> fin_cases j <;>
            first | exact (hne rfl).elim | (rw [tetFaceNormal_inner_ne (by decide), cos_thetaTet])
        rw [hi, hj, hij]; norm_num
      have hnn : 0 ≤ (2 : ℝ) / √3 := by positivity
      nlinarith [norm_nonneg (n i + n j)]
    have htriple : ‖n 0 + n 1 + n 2‖ ≤ 2 / √3 := by
      have hsq : ‖n 0 + n 1 + n 2‖ ^ 2 = 1 := by
        rw [norm_sq_E_eq]; simp [n, tetFaceNormal]
        have hs3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs3]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      have hlt : (1 : ℝ) ≤ (2 / √3) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [norm_nonneg (n 0 + n 1 + n 2), (by positivity : (0 : ℝ) ≤ 2 / √3)]
    have hone : ∀ k : Fin 3, ‖n k‖ ≤ 2 / √3 := fun k => by
      have hk : ‖n k‖ = 1 := by fin_cases k <;> exact tetFaceNormal_norm _
      rw [hk]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith [sqrt_three_lt]
    have hcs_le : ∀ w : E, ‖w‖ ≤ 2 / √3 → inner ℝ d w ≤ (2 / √3) * ‖d‖ := fun w hw => by
      have h1 := (abs_le.mp (abs_real_inner_le_norm d w)).2
      nlinarith [norm_nonneg d]
    dsimp only [δ]
    rcases le_total 0 (inner ℝ d (n 0)) with h0 | h0 <;>
      rcases le_total 0 (inner ℝ d (n 1)) with h1 | h1 <;>
      rcases le_total 0 (inner ℝ d (n 2)) with h2 | h2
    · rw [max_eq_right h0, max_eq_right h1, max_eq_right h2]
      have := hcs_le (n 0 + n 1 + n 2) htriple
      rw [inner_add_right, inner_add_right] at this; linarith
    · rw [max_eq_right h0, max_eq_right h1, max_eq_left h2]
      have := hcs_le (n 0 + n 1) (hpair 0 1 (by decide))
      rw [inner_add_right] at this; linarith
    · rw [max_eq_right h0, max_eq_left h1, max_eq_right h2]
      have := hcs_le (n 0 + n 2) (hpair 0 2 (by decide))
      rw [inner_add_right] at this; linarith
    · rw [max_eq_right h0, max_eq_left h1, max_eq_left h2]
      have := hcs_le (n 0) (hone 0); linarith
    · rw [max_eq_left h0, max_eq_right h1, max_eq_right h2]
      have := hcs_le (n 1 + n 2) (hpair 1 2 (by decide))
      rw [inner_add_right] at this; linarith
    · rw [max_eq_left h0, max_eq_right h1, max_eq_left h2]
      have := hcs_le (n 1) (hone 1); linarith
    · rw [max_eq_left h0, max_eq_left h1, max_eq_right h2]
      have := hcs_le (n 2) (hone 2); linarith
    · rw [max_eq_left h0, max_eq_left h1, max_eq_left h2]
      have : 0 ≤ (2 / √3) * ‖d‖ := by positivity
      linarith
  have hloss : (δ 0 + δ 1 + δ 2) / 12 < 5288 / 1000000 := by
    have hgv : RvParam / RtParam = 5 / 91 := by unfold RvParam RtParam; norm_num
    rw [hgv] at hd
    have h1 : (2 / √3) * (5 / 91 : ℝ) / 12 < 5288 / 1000000 := by
      have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 12), div_mul_eq_mul_div, div_lt_iff₀ hs3]
      nlinarith [sqrt_three_gt]
    have h2 : (2 / √3) * ‖d‖ < (2 / √3) * (5 / 91 : ℝ) :=
      mul_lt_mul_of_pos_left hd (by positivity)
    linarith
  linarith [sigma_intCvTet_ge, omegaVTet_gt]


theorem sigma_vertex_neighbor_ge {v : E} (hv_out : v ∉ interior Ktet)
    (hv : (Ktet ∩ Metric.ball v RvParam).Nonempty) :
    (3858 : ℝ) / 100000 ≤ sigma { u : E | v + RtParam • u ∈ interior Ktet } := by
  rcases hv with ⟨x0, hx0K, hx0B⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx0B
  have hRt_pos : 0 < RtParam := by unfold RtParam; norm_num
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hcase2 : ∃ i : Fin 4, inner ℝ x0 (tetFaceNormal i) ≤ 1 / √3 - (RtParam + RvParam)
  ·
    rcases hcase2 with ⟨i, hi_le⟩
    rcases exists_td_map_vert_to_zero i with ⟨Q, hQK, _, hQvi⟩
    have hpre : { u : E | v + RtParam • u ∈ interior Ktet } =
        Q ⁻¹' { u' : E | Q v + RtParam • u' ∈ interior Ktet } := by
      ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hset : Ktet = Q.toHomeomorph ⁻¹' Ktet := by ext y; exact (hQK y).symm
      conv_lhs => rw [hset, ← Q.toHomeomorph.preimage_interior]
      change Q (v + RtParam • u) ∈ interior Ktet ↔ _; rw [map_add, map_smul]
    rw [hpre, sigma_preimage_isometry]
    set x' : E := Q x0
    set v' : E := Q v
    have hx'K : x' ∈ Ktet := (hQK x0).mpr hx0K
    have hdist' : ‖x' - v'‖ < RvParam := by dsimp only [x', v']; rw [← map_sub, Q.norm_map]; exact hx0B
    have hx'_f0 : inner ℝ x' (tetFaceNormal 0) ≤ 1 / √3 - (RtParam + RvParam) := by
      have h0 : Q (tetFaceNormal i) = tetFaceNormal 0 := by
        have h1 : tetFaceNormal i = (-(1 / √3)) • tetVert i := by
          fin_cases i <;> ext m <;> fin_cases m <;> simp [tetFaceNormal, tetVert, neg_div]
        have h2 : tetFaceNormal 0 = (-(1 / √3)) • !₂[1, 1, 1] := by
          ext m; fin_cases m <;> simp [tetFaceNormal, neg_div]
        rw [h1, map_smul, hQvi, ← h2]
      dsimp only [x']; rw [← h0, Q.inner_map_map]; exact hi_le
    let d : E := RtParam⁻¹ • (v' - x')
    have hd_lt : ‖d‖ < RvParam / RtParam := by
      dsimp only [d]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRt_pos),
        norm_sub_rev, inv_mul_lt_iff₀ hRt_pos, mul_comm, div_mul_cancel₀ _ hRt_pos.ne']
      exact hdist'
    refine le_trans (sigma_intCvTet_shifted_ge hd_lt) (sigma_mono_on_sphere fun u hu huC => ?_)
    set w : E := u + d
    have hw_eq : v' + RtParam • u = x' + RtParam • w := by
      dsimp only [w, d]; rw [smul_add, smul_inv_smul₀ hRt_pos.ne']; abel
    rw [Set.mem_ofPred_eq, hw_eq, interior_Ktet_eq, Set.mem_ofPred_eq]
    intro f
    rw [tetFaceVal_eq_inner]
    have hxf : inner ℝ x' (tetFaceNormal f) ≤ 1 / √3 := by
      have h1 := (mem_Ktet_iff x').mp hx'K f
      rw [tetFaceVal_eq_inner] at h1
      rw [le_div_iff₀ hs3]; linarith
    have hmul : √3 * (1 / √3) = 1 := by field_simp [hs3.ne']
    match f with
    | 0 =>
      rw [← hw_eq, show v' + RtParam • u = x' + (v' - x') + RtParam • u by abel,
        inner_add_left, inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      have hcs1 : inner ℝ (v' - x') (tetFaceNormal 0) < RvParam := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm (v' - x') (tetFaceNormal 0))).2
        rw [tetFaceNormal_norm, mul_one, norm_sub_rev] at h1; linarith
      have hcs2 : inner ℝ u (tetFaceNormal 0) ≤ 1 := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm u (tetFaceNormal 0))).2
        rw [tetFaceNormal_norm, hu, mul_one] at h1; exact h1
      have hrt : RtParam * inner ℝ u (tetFaceNormal 0) ≤ RtParam := by nlinarith
      have hsum : inner ℝ x' (tetFaceNormal 0) + inner ℝ (v' - x') (tetFaceNormal 0) +
          RtParam * inner ℝ u (tetFaceNormal 0) < 1 / √3 := by linarith
      nlinarith
    | 1 =>
      rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
      have hrt : RtParam * inner ℝ w (tetFaceNormal 1) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.1
      nlinarith
    | 2 =>
      rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
      have hrt : RtParam * inner ℝ w (tetFaceNormal 2) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.2.1
      nlinarith
    | 3 =>
      rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
      have hrt : RtParam * inner ℝ w (tetFaceNormal 3) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.2.2
      nlinarith
  ·
    push Not at hcase2
    set M : ℝ := √3 * (RtParam + RvParam) - 1
    have hM_pos : 0 < M := by unfold M RtParam RvParam; nlinarith [sqrt_three_gt]
    have hface_neg : ∀ f : Fin 4, tetFaceVal f (-x0) < M := by
      intro f
      have h1 := hcase2 f
      have h2 : tetFaceVal f (-x0) = -(√3 * inner ℝ x0 (tetFaceNormal f)) := by
        rw [tetFaceVal_eq_inner, inner_neg_left]; ring
      have hmul : √3 * (1 / √3) = 1 := by field_simp [hs3.ne']
      unfold M; nlinarith
    have hx0_coords : |x0 0| < M ∧ |x0 1| < M ∧ |x0 2| < M := by
      have h0 := hface_neg 0; have h1 := hface_neg 1; have h2 := hface_neg 2; have h3 := hface_neg 3
      simp only [tetFaceVal, PiLp.neg_apply] at h0 h1 h2 h3
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hx0_norm : ‖x0‖ < √3 * M := by
      have hsq : ‖x0‖ ^ 2 < (√3 * M) ^ 2 := by
        rw [norm_sq_E_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith [sq_abs (x0 0), sq_abs (x0 1), sq_abs (x0 2),
          abs_lt.mp hx0_coords.1, abs_lt.mp hx0_coords.2.1, abs_lt.mp hx0_coords.2.2]
      nlinarith [norm_nonneg x0, mul_pos hs3 hM_pos]
    have hv_ge : 1 / √3 ≤ ‖v‖ := by
      by_contra hlt; push Not at hlt
      exact hv_out (ball_inv_sqrt_three_subset_interior_Ktet (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
    have hv_le : ‖v‖ < 1198 / 1000 := by
      have htri : ‖v‖ ≤ ‖x0‖ + ‖x0 - v‖ := by
        have : v = x0 - (x0 - v) := by abel
        calc ‖v‖ = ‖x0 - (x0 - v)‖ := by rw [← this]
          _ ≤ ‖x0‖ + ‖x0 - v‖ := norm_sub_le _ _
      have hM_val : √3 * M = 3 * (RtParam + RvParam) - √3 := by
        dsimp only [M]; rw [mul_sub, mul_one, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
      unfold RtParam RvParam at hM_val; unfold RvParam at hx0B
      linarith [sqrt_three_gt]
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_ge
    let n : E := -(‖v‖⁻¹ • v)
    have hn : ‖n‖ = 1 := by
      dsimp only [n]; rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    set c_cap : ℝ := (‖v‖ ^ 2 + RtParam ^ 2 - 1 / 3) / (2 * RtParam * ‖v‖)
    have hc_lt : c_cap < 89 / 100 := by
      dsimp only [c_cap]; rw [div_lt_iff₀ (by positivity)]
      have hv_lo : (57735 / 100000 : ℝ) < ‖v‖ := by linarith [inv_sqrt_three_gt]
      have hRt_val : RtParam = 91 / 100 := rfl
      rw [hRt_val]
      have hconv : ‖v‖ ^ 2 ≤ (57735 / 100000 + 1198 / 1000) * ‖v‖ - (57735 / 100000) * (1198 / 1000) := by
        nlinarith only [hv_lo, hv_le]
      nlinarith only [hconv, hv_lo, hv_le]
    have hc_gt : -1 ≤ c_cap := by
      dsimp only [c_cap]; rw [le_div_iff₀ (by positivity)]
      have h1 : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hinv_nn : (0 : ℝ) ≤ 1 / √3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
      nlinarith only [hv_ge, hRt_pos, h1, hinv_nn]
    have hcap_sub : ∀ u : E, ‖u‖ = 1 → c_cap < inner ℝ u n → v + RtParam • u ∈ interior Ktet := by
      intro u hu hcu
      apply ball_inv_sqrt_three_subset_interior_Ktet
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖v + RtParam • u‖ ^ 2 < (1 / √3) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hexp : ‖v + RtParam • u‖ ^ 2 = ‖v‖ ^ 2 + 2 * RtParam * inner ℝ u v + RtParam ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, real_inner_comm v u]
          simp only [conj_trivial]; ring
        have hdot : inner ℝ u v = -(‖v‖ * inner ℝ u n) := by
          dsimp only [n]; rw [inner_neg_right, inner_smul_right]
          field_simp [hv_pos.ne']
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * RtParam * ‖v‖)).mp hcu
        rw [hexp, hdot]; nlinarith only [hmul]
      have hinv_nn : (0 : ℝ) ≤ 1 / √3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
      nlinarith [norm_nonneg (v + RtParam • u), hinv_nn]
    have hsig := sigma_cap_inner_gt hn hc_gt (by linarith)
    have hmono : sigma { u : E | c_cap < inner ℝ u n } ≤ sigma { u : E | v + RtParam • u ∈ interior Ktet } :=
      sigma_mono_on_sphere hcap_sub
    linarith

theorem vertex_neighbors_card_le_24 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) {i : Fin 4}
    (F : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hFP : ∀ g ∈ F, g ∈ P ∧ g ≠ g0 ∧
      (rigidBody g ∩ Metric.ball (g0.1 + g0.2 (tetVert i)) RvParam).Nonempty) :
    F.card ≤ 24 := by
  classical
  set v : E := g0.1 + g0.2 (tetVert i)
  have hg0_not : g0 ∉ F := fun hm => (hFP g0 hm).2.1 rfl
  let F' : Finset (E × (E ≃ₗᵢ[ℝ] E)) := insert g0 F
  let A : (E × (E ≃ₗᵢ[ℝ] E)) → Set E := fun g => { u : E | v + RtParam • u ∈ interior (rigidBody g) }
  have hmA : ∀ g ∈ F', MeasurableSet (A g) := fun g _ =>
    (isOpen_interior.preimage (continuous_const.add (continuous_const_smul RtParam))).measurableSet
  have hdisj : Set.PairwiseDisjoint (F' : Set (E × (E ≃ₗᵢ[ℝ] E)))
      (fun g => A g ∩ Metric.sphere (0 : E) 1) := by
    intro g1 hg1 g2 hg2 hne
    change Disjoint (A g1 ∩ Metric.sphere (0 : E) 1) (A g2 ∩ Metric.sphere (0 : E) 1)
    rw [Set.disjoint_left]; intro u ⟨hu1, _⟩ ⟨hu2, _⟩
    have h1P : g1 ∈ P := (Finset.mem_insert.mp (Finset.mem_coe.mp hg1)).elim (fun h => h ▸ hg0) (fun hm => (hFP g1 hm).1)
    have h2P : g2 ∈ P := (Finset.mem_insert.mp (Finset.mem_coe.mp hg2)).elim (fun h => h ▸ hg0) (fun hm => (hFP g2 hm).1)
    exact Set.disjoint_left.mp (hP h1P h2P hne) hu1 hu2
  have hsum := sigma_sum_le_one F' A hmA hdisj
  rw [Finset.sum_insert hg0_not] at hsum
  have hrb_int : ∀ (g : E × (E ≃ₗᵢ[ℝ] E)) (y : E),
      y ∈ interior (rigidBody g) ↔ g.2.symm (y - g.1) ∈ interior Ktet := by
    intro g y
    let φ : E ≃ₜ E := g.2.toHomeomorph.trans (Homeomorph.addLeft g.1)
    have hφ_symm : ∀ z : E, φ.symm z = g.2.symm (z - g.1) := fun z => by
      change g.2.symm (-g.1 + z) = g.2.symm (z - g.1); congr 1; abel
    have hrb : rigidBody g = φ.symm ⁻¹' Ktet := by
      ext z; simp only [rigidBody, Set.mem_image, Set.mem_preimage, hφ_symm]
      constructor
      · rintro ⟨x, hx, rfl⟩; have : g.1 + g.2 x - g.1 = g.2 x := by abel
        rwa [this, g.2.symm_apply_apply]
      · intro hz; exact ⟨g.2.symm (z - g.1), hz, by rw [g.2.apply_symm_apply]; abel⟩
    rw [hrb, ← φ.symm.preimage_interior, Set.mem_preimage, hφ_symm]
  have hhost : omegaVTet ≤ sigma (A g0) := by
    rcases exists_td_map_vert_to_zero i with ⟨Q, hQK, _, hQv⟩
    let R : E ≃ₗᵢ[ℝ] E := g0.2.symm.trans Q
    have hpre : A g0 = R ⁻¹' { u' : E | !₂[1, 1, 1] + RtParam • u' ∈ interior Ktet } := by
      ext u; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, hrb_int]
      have hset : Ktet = Q.toHomeomorph ⁻¹' Ktet := by ext y; exact (hQK y).symm
      conv_lhs => rw [hset, ← Q.toHomeomorph.preimage_interior]
      change Q (g0.2.symm (v + RtParam • u - g0.1)) ∈ interior Ktet ↔ _
      have harg : Q (g0.2.symm (v + RtParam • u - g0.1)) = !₂[1, 1, 1] + RtParam • R u := by
        dsimp only [v, R]
        have : g0.1 + g0.2 (tetVert i) + RtParam • u - g0.1 = g0.2 (tetVert i) + RtParam • u := by abel
        rw [this, map_add, map_smul, g0.2.symm_apply_apply, map_add, map_smul, hQv]; rfl
      rw [harg]
    rw [hpre, sigma_preimage_isometry]
    refine le_trans sigma_intCvTet_ge (sigma_mono_on_sphere fun u hu huC => ?_)
    rw [Set.mem_ofPred_eq, interior_Ktet_eq, Set.mem_ofPred_eq]
    intro f
    have hRt_pos : 0 < RtParam := by unfold RtParam; norm_num
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    rw [tetFaceVal_eq_inner, inner_add_left, inner_smul_left]; simp only [conj_trivial]
    match f with
    | 0 =>
      have h0 : inner ℝ (!₂[1, 1, 1] : E) (tetFaceNormal 0) = -√3 := by
        rw [inner_E_eq]; simp [tetFaceNormal]
        field_simp [hs3.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hcs : inner ℝ u (tetFaceNormal 0) ≤ 1 := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm u (tetFaceNormal 0))).2
        rw [tetFaceNormal_norm, hu, mul_one] at h1; exact h1
      rw [h0]; unfold RtParam; nlinarith [sqrt_three_gt, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    | 1 =>
      have h1 : √3 * inner ℝ (!₂[1, 1, 1] : E) (tetFaceNormal 1) = 1 := by
        rw [← tetFaceVal_eq_inner]; simp [tetFaceVal]
      have hrt : RtParam * inner ℝ u (tetFaceNormal 1) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.1
      nlinarith
    | 2 =>
      have h2 : √3 * inner ℝ (!₂[1, 1, 1] : E) (tetFaceNormal 2) = 1 := by
        rw [← tetFaceVal_eq_inner]; simp [tetFaceVal]
      have hrt : RtParam * inner ℝ u (tetFaceNormal 2) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.2.1
      nlinarith
    | 3 =>
      have h3 : √3 * inner ℝ (!₂[1, 1, 1] : E) (tetFaceNormal 3) = 1 := by
        rw [← tetFaceVal_eq_inner]; simp [tetFaceVal]
      have hrt : RtParam * inner ℝ u (tetFaceNormal 3) < 0 := mul_neg_of_pos_of_neg hRt_pos huC.2.2
      nlinarith
  have hneigh : ∀ g ∈ F, (3858 : ℝ) / 100000 ≤ sigma (A g) := by
    intro g hg
    rcases hFP g hg with ⟨hgP, hne, q, hqR, hqB⟩
    let v' : E := g.2.symm (v - g.1)
    have hpre : A g = g.2.symm ⁻¹' { u' : E | v' + RtParam • u' ∈ interior Ktet } := by
      ext u; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, hrb_int]
      have harg : g.2.symm (v + RtParam • u - g.1) = v' + RtParam • g.2.symm u := by
        dsimp only [v']; rw [show v + RtParam • u - g.1 = (v - g.1) + RtParam • u by abel, map_add, map_smul]
      rw [harg]
    rw [hpre, sigma_preimage_isometry]
    have hv'_out : v' ∉ interior Ktet := by
      intro hm
      have hv_int : v ∈ interior (rigidBody g) := (hrb_int g v).mpr hm
      have hv_clos : v ∈ closure (interior (rigidBody g0)) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        let δ : ℝ := min (1 / 2) (ε / 4)
        have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨g0.1 + g0.2 ((1 - δ) • tetVert i), ?_, ?_⟩
        · rw [hrb_int]
          have harg : g0.2.symm (g0.1 + g0.2 ((1 - δ) • tetVert i) - g0.1) = (1 - δ) • tetVert i := by
            rw [show g0.1 + g0.2 ((1 - δ) • tetVert i) - g0.1 = g0.2 ((1 - δ) • tetVert i) by abel,
              g0.2.symm_apply_apply]
          rw [harg, interior_Ktet_eq, Set.mem_ofPred_eq]
          intro f
          rw [tetFaceVal_eq_inner, inner_smul_left]; simp only [conj_trivial]
          have hmK : √3 * inner ℝ (tetVert i) (tetFaceNormal f) ≤ 1 := by
            rw [← tetFaceVal_eq_inner]; exact (mem_Ktet_iff _).mp (tetVert_mem_Ktet i) f
          nlinarith
        · rw [dist_eq_norm]
          have hdiff : v - (g0.1 + g0.2 ((1 - δ) • tetVert i)) = g0.2 (δ • tetVert i) := by
            dsimp only [v]; rw [sub_smul, one_smul, map_sub]; abel
          rw [hdiff, g0.2.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
          have hvn : ‖tetVert i‖ ≤ √3 := by
            have := Ktet_subset_closedBall_sqrt3 (tetVert_mem_Ktet i)
            simpa [Metric.mem_closedBall, dist_zero_right] using this
          have hδe : δ ≤ ε / 4 := min_le_right _ _
          nlinarith [sqrt_three_lt]
      rcases Metric.isOpen_iff.mp isOpen_interior v hv_int with ⟨ε, hε, hball⟩
      rcases Metric.mem_closure_iff.mp hv_clos ε hε with ⟨y, hy0, hyd⟩
      exact Set.disjoint_left.mp (hP hgP hg0 hne) (hball (by simpa [dist_comm] using hyd)) hy0
    have hhit' : (Ktet ∩ Metric.ball v' RvParam).Nonempty := by
      rcases hqR with ⟨x0, hx0K, rfl⟩
      refine ⟨x0, hx0K, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hqB ⊢
      have hdiff : x0 - v' = g.2.symm ((g.1 + g.2 x0) - v) := by
        dsimp only [v']
        conv_rhs => rw [show (g.1 + g.2 x0) - v = g.2 x0 - (v - g.1) by abel,
          map_sub, g.2.symm_apply_apply]
      rw [hdiff, g.2.symm.norm_map]; exact hqB
    exact sigma_vertex_neighbor_ge hv'_out hhit'
  have hsum_ge : omegaVTet + (F.card : ℝ) * (3858 / 100000) ≤ 1 := by
    have h1 : (F.card : ℝ) * (3858 / 100000 : ℝ) = ∑ _g ∈ F, (3858 / 100000 : ℝ) := by simp
    rw [h1]
    exact le_trans (add_le_add hhost (Finset.sum_le_sum hneigh)) hsum
  have hcard_lt25 : (F.card : ℝ) < 25 := by linarith [omegaVTet_gt]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hcard_lt25)

end TetrahedronPacking
