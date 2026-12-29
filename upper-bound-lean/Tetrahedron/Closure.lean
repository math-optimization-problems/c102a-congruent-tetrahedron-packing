module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.Geom
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory
open scoped ENNReal BigOperators


lemma rigidBody_mem_iff (g : E × (E ≃ₗᵢ[ℝ] E)) (y : E) :
    y ∈ rigidBody g ↔ g.2.symm (y - g.1) ∈ Ktet := by
  simp only [rigidBody, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [show g.1 + g.2 x - g.1 = g.2 x by abel, g.2.symm_apply_apply]; exact hx
  · intro hy; exact ⟨g.2.symm (y - g.1), hy, by rw [g.2.apply_symm_apply]; abel⟩

lemma interior_rigidBody_mem_iff (g : E × (E ≃ₗᵢ[ℝ] E)) (y : E) :
    y ∈ interior (rigidBody g) ↔ g.2.symm (y - g.1) ∈ interior Ktet := by
  let φ : E ≃ₜ E := g.2.toHomeomorph.trans (Homeomorph.addLeft g.1)
  have hφ_symm : ∀ z : E, φ.symm z = g.2.symm (z - g.1) := fun z => by
    change g.2.symm (-g.1 + z) = g.2.symm (z - g.1); congr 1; abel
  have hrb : rigidBody g = φ.symm ⁻¹' Ktet := by
    ext z; rw [rigidBody_mem_iff, Set.mem_preimage, hφ_symm]
  rw [hrb, ← φ.symm.preimage_interior, Set.mem_preimage, hφ_symm]

theorem Ktet_nearest_and_halfspace {p : E} (hp_out : p ∉ interior Ktet) :
    ∃ (q0 : E) (w : E), q0 ∈ Ktet ∧ ‖w‖ = 1 ∧
      (∀ y ∈ Ktet, ‖q0 - p‖ ≤ inner ℝ (y - p) w) ∧
      (∀ y ∈ Ktet, ‖q0 - p‖ ≤ ‖y - p‖) := by
  by_cases hpK : p ∈ Ktet
  · rw [interior_Ktet_eq, Set.mem_ofPred_eq] at hp_out; push Not at hp_out
    rcases hp_out with ⟨f, hf_ge⟩
    have hf_eq : tetFaceVal f p = 1 := le_antisymm ((mem_Ktet_iff p).mp hpK f) hf_ge
    refine ⟨p, -tetFaceNormal f, hpK, by rw [norm_neg]; exact tetFaceNormal_norm f, ?_, ?_⟩
    · intro y hy
      rw [sub_self, norm_zero, inner_neg_right, neg_nonneg]
      have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : √3 * inner ℝ (y - p) (tetFaceNormal f) = tetFaceVal f y - tetFaceVal f p := by
        rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
      have hyf : tetFaceVal f y ≤ 1 := (mem_Ktet_iff y).mp hy f
      nlinarith
    · intro y _; rw [sub_self, norm_zero]; exact norm_nonneg _
  · have hcompact : IsCompact Ktet :=
      (isCompact_closedBall (0 : E) √3).of_isClosed_subset Ktet_closed Ktet_subset_closedBall_sqrt3
    have hne : Ktet.Nonempty := ⟨0, by simp [Ktet]⟩
    rcases hcompact.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn with ⟨q0, hq0K, hmin⟩
    have hne_pq : q0 ≠ p := fun h => hpK (h ▸ hq0K)
    set d : ℝ := ‖q0 - p‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne_pq)
    let w : E := d⁻¹ • (q0 - p)
    have hw : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
        inv_mul_cancel₀ hd_pos.ne']
    have hmin_norm : ∀ y ∈ Ktet, d ≤ ‖y - p‖ := fun y hy => by
      simpa [dist_eq_norm, d] using hmin hy
    refine ⟨q0, w, hq0K, hw, ?_, hmin_norm⟩
    intro y hy
    have hinner : 0 ≤ inner ℝ (y - q0) (q0 - p) := by
      by_contra hlt; push Not at hlt
      let t : ℝ := min (1 / 2) ((-inner ℝ (y - q0) (q0 - p)) / (‖y - q0‖ ^ 2 + 1))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hzK : (1 - t) • q0 + t • y ∈ Ktet := Ktet_convex hq0K hy (by linarith) ht0.le (by ring)
      have hz_eq : ((1 - t) • q0 + t • y) - p = (q0 - p) + t • (y - q0) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hsq : ‖((1 - t) • q0 + t • y) - p‖ ^ 2 < d ^ 2 := by
        rw [hz_eq, norm_add_sq_real, inner_smul_right, real_inner_comm (y - q0) (q0 - p),
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
        have ht_ub : t * (‖y - q0‖ ^ 2 + 1) ≤ -inner ℝ (y - q0) (q0 - p) := by
          have := min_le_right (1 / 2) ((-inner ℝ (y - q0) (q0 - p)) / (‖y - q0‖ ^ 2 + 1))
          exact (le_div_iff₀ (by positivity : 0 < ‖y - q0‖ ^ 2 + 1)).mp this
        nlinarith [sq_nonneg ‖y - q0‖]
      have hge := hmin_norm _ hzK
      nlinarith [norm_nonneg (((1 - t) • q0 + t • y) - p)]
    have hsplit : inner ℝ (y - p) (q0 - p) = d ^ 2 + inner ℝ (y - q0) (q0 - p) := by
      rw [show y - p = (q0 - p) + (y - q0) by abel, inner_add_left, real_inner_self_eq_norm_sq]
    dsimp only [w]; rw [inner_smul_right, hsplit]
    rw [← div_eq_inv_mul, le_div_iff₀ hd_pos]; nlinarith


private lemma cap_sep_arccos_le {a b : E} {α β : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hαp : 0 < α) (hαh : α ≤ π / 2) (hβp : 0 < β) (hβh : β ≤ π / 2)
    (hdisj : ∀ u : E, ‖u‖ = 1 → ¬ (Real.cos α < inner ℝ u a ∧ Real.cos β < inner ℝ u b)) :
    α + β ≤ Real.arccos (inner ℝ a b) := by
  set φ : ℝ := Real.arccos (inner ℝ a b)
  have hab_le : |inner ℝ a b| ≤ 1 := by
    have := abs_real_inner_le_norm a b; rwa [ha, hb, mul_one] at this
  have hcosφ : Real.cos φ = inner ℝ a b := Real.cos_arccos (abs_le.mp hab_le).1 (abs_le.mp hab_le).2
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφpi : φ ≤ π := Real.arccos_le_pi _
  by_contra hlt; push Not at hlt
  have hcos_lt1_α : Real.cos α < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hαp.le, by linarith [Real.pi_pos]⟩ hαp
    rwa [Real.cos_zero] at this
  have hcos_lt1_β : Real.cos β < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hβp.le, by linarith [Real.pi_pos]⟩ hβp
    rwa [Real.cos_zero] at this
  by_cases hφ_lt_β : φ < β
  · have hcβ : Real.cos β < Real.cos φ :=
      Real.strictAntiOn_cos ⟨hφ0, hφpi⟩ ⟨hβp.le, by linarith [Real.pi_pos]⟩ hφ_lt_β
    exact hdisj a ha ⟨by rw [real_inner_self_eq_norm_sq, ha]; norm_num; exact hcos_lt1_α,
      by rwa [← hcosφ]⟩
  by_cases hφ_lt_α : φ < α
  · have hcα : Real.cos α < Real.cos φ :=
      Real.strictAntiOn_cos ⟨hφ0, hφpi⟩ ⟨hαp.le, by linarith [Real.pi_pos]⟩ hφ_lt_α
    exact hdisj b hb ⟨by rw [real_inner_comm a b, ← hcosφ]; exact hcα,
      by rw [real_inner_self_eq_norm_sq, hb]; norm_num; exact hcos_lt1_β⟩
  push Not at hφ_lt_β hφ_lt_α
  have hφp : 0 < φ := lt_of_lt_of_le hαp hφ_lt_α
  have hφ_lt_pi : φ < π := by linarith
  set γ : ℝ := (φ + α - β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt_α : γ < α := by dsimp only [γ]; linarith
  have hφγ_pos : 0 < φ - γ := by dsimp only [γ]; linarith
  have hφγ_lt_β : φ - γ < β := by dsimp only [γ]; linarith
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφp hφ_lt_pi
  let b_perp : E := (Real.sin φ)⁻¹ • (b - Real.cos φ • a)
  have hbp_orth : inner ℝ a b_perp = 0 := by
    dsimp only [b_perp]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ha, hcosφ]; ring
  have hbp_norm : ‖b_perp‖ = 1 := by
    have hsq : ‖b_perp‖ ^ 2 = 1 := by
      dsimp only [b_perp]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsinφ), mul_pow,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, hb,
        inner_smul_right, real_inner_comm a b, hcosφ]
      have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
      field_simp [hsinφ.ne']; rw [← hcosφ]; linarith
    nlinarith [norm_nonneg b_perp]
  let u : E := Real.cos γ • a + Real.sin γ • b_perp
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, ha, hbp_norm, inner_smul_left, inner_smul_right, hbp_orth]
      simp only [conj_trivial, mul_zero, one_pow, mul_one, add_zero]
      exact Real.cos_sq_add_sin_sq γ
    nlinarith [norm_nonneg u]
  have hua : inner ℝ u a = Real.cos γ := by
    dsimp only [u]; rw [inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, ha, real_inner_comm a b_perp, hbp_orth]
    simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero]
  have hub : inner ℝ u b = Real.cos (φ - γ) := by
    have hb_eq : b = Real.cos φ • a + Real.sin φ • b_perp := by
      dsimp only [b_perp]; rw [smul_inv_smul₀ hsinφ.ne']; abel
    have hlin : ∀ (bp : E), ‖bp‖ = 1 → inner ℝ a bp = 0 →
        inner ℝ (Real.cos γ • a + Real.sin γ • bp) (Real.cos φ • a + Real.sin φ • bp) = Real.cos (φ - γ) := by
      intro bp hbpn hbpo
      have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
      have hbb : inner ℝ bp bp = 1 := by rw [real_inner_self_eq_norm_sq, hbpn]; norm_num
      have hba : inner ℝ bp a = 0 := by rw [real_inner_comm a bp]; exact hbpo
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, haa, hbb, hbpo, hba, Real.cos_sub]
      simp only [conj_trivial]; ring
    rw [hb_eq]; exact hlin b_perp hbp_norm hbp_orth
  have hcos_a : Real.cos α < Real.cos γ :=
    Real.strictAntiOn_cos ⟨hγ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨hαp.le, by linarith [Real.pi_pos]⟩ hγ_lt_α
  have hcos_b : Real.cos β < Real.cos (φ - γ) :=
    Real.strictAntiOn_cos ⟨hφγ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨hβp.le, by linarith [Real.pi_pos]⟩ hφγ_lt_β
  exact hdisj u hu_norm ⟨by rwa [hua], by rwa [hub]⟩

private lemma wedge_bisector_in_open {n1 n2 : E}
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet) :
    let b0 : E := (-(2 * Real.sin (thetaTet / 2))⁻¹) • (n1 + n2)
    ‖b0‖ = 1 ∧ ∀ u : E, ‖u‖ = 1 → Real.cos (thetaTet / 2) < inner ℝ u b0 →
      inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 := by
  intro b0
  have hsin_h : 0 < Real.sin (thetaTet / 2) := by rw [sin_half_thetaTet_eq]; positivity
  have hcos_eq : Real.cos thetaTet = 1 - 2 * Real.sin (thetaTet / 2) ^ 2 := by
    have := Real.cos_two_mul' (thetaTet / 2); rw [show 2 * (thetaTet / 2) = thetaTet by ring] at this
    linarith [Real.sin_sq_add_cos_sq (thetaTet / 2)]
  have hnorm_sum : ‖n1 + n2‖ = 2 * Real.sin (thetaTet / 2) := by
    have hsq : ‖n1 + n2‖ ^ 2 = (2 * Real.sin (thetaTet / 2)) ^ 2 := by
      rw [norm_add_sq_real, hn1, hn2, hdot]; linarith
    nlinarith [norm_nonneg (n1 + n2)]
  have hb0_norm : ‖b0‖ = 1 := by
    dsimp only [b0]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (by positivity)),
      hnorm_sum, inv_mul_cancel₀ (by positivity)]
  refine ⟨hb0_norm, fun u hu hub => ?_⟩
  have hbn1 : inner ℝ b0 n1 = -Real.sin (thetaTet / 2) := by
    dsimp only [b0]; rw [inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hn1,
      real_inner_comm n1 n2, hdot]
    simp only [conj_trivial]; field_simp [hsin_h.ne']; linarith
  have hbn2 : inner ℝ b0 n2 = -Real.sin (thetaTet / 2) := by
    dsimp only [b0]; rw [inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hn2, hdot]
    simp only [conj_trivial]; field_simp [hsin_h.ne']; linarith
  have hcheck : ∀ n : E, ‖n‖ = 1 → inner ℝ b0 n = -Real.sin (thetaTet / 2) → inner ℝ u n < 0 := by
    intro n hn hbn
    set c : ℝ := inner ℝ u b0
    have hc_gt : Real.cos (thetaTet / 2) < c := hub
    have hc_pos : 0 < c := lt_of_le_of_lt (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [thetaTet_pos, Real.pi_pos], by linarith [thetaTet_lt_pi]⟩) hc_gt
    let u_p : E := u - c • b0
    let n_p : E := n - (-Real.sin (thetaTet / 2)) • b0
    have huc : inner ℝ u b0 = c := rfl
    have hnb : inner ℝ n b0 = -Real.sin (thetaTet / 2) := by rw [real_inner_comm b0 n]; exact hbn
    have hup_sq : ‖u_p‖ ^ 2 = 1 - c ^ 2 := by
      dsimp only [u_p]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hu, hb0_norm, inner_smul_right, huc]; ring
    have hnp_sq : ‖n_p‖ ^ 2 = Real.cos (thetaTet / 2) ^ 2 := by
      dsimp only [n_p]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hn, hb0_norm, inner_smul_right, hnb]
      linarith [Real.sin_sq_add_cos_sq (thetaTet / 2)]
    have hdecomp : inner ℝ u n = c * (-Real.sin (thetaTet / 2)) + inner ℝ u_p n_p := by
      have hgen : ∀ (b : E), ‖b‖ = 1 → inner ℝ u b = c → inner ℝ b n = -Real.sin (thetaTet / 2) →
          inner ℝ u n = c * (-Real.sin (thetaTet / 2)) +
            inner ℝ (u - c • b) (n - (-Real.sin (thetaTet / 2)) • b) := by
        intro b hbnorm hub' hbn'
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hbnorm, hbn', hub']
        simp only [conj_trivial]; ring
      exact hgen b0 hb0_norm huc hbn
    have hcs : inner ℝ u_p n_p ≤ ‖u_p‖ * ‖n_p‖ := (abs_le.mp (abs_real_inner_le_norm u_p n_p)).2
    have hprod_lt : ‖u_p‖ * ‖n_p‖ < c * Real.sin (thetaTet / 2) := by
      have hsq_lt : (‖u_p‖ * ‖n_p‖) ^ 2 < (c * Real.sin (thetaTet / 2)) ^ 2 := by
        rw [mul_pow, hup_sq, hnp_sq, mul_pow]
        have h1 : Real.cos (thetaTet / 2) ^ 2 < c ^ 2 := by
          have hcos_nn : 0 ≤ Real.cos (thetaTet / 2) := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [thetaTet_pos, Real.pi_pos], by linarith [thetaTet_lt_pi]⟩
          nlinarith
        have hsc := Real.sin_sq_add_cos_sq (thetaTet / 2)
        nlinarith
      nlinarith [norm_nonneg u_p, norm_nonneg n_p, mul_pos hc_pos hsin_h]
    linarith
  exact ⟨hcheck n1 hn1 hbn1, hcheck n2 hn2 hbn2⟩

private lemma disjoint_caps_arccos_sum_le {n1 n2 w1 w2 : E} {t1 t2 : ℝ}
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hw1 : ‖w1‖ = 1) (hw2 : ‖w2‖ = 1)
    (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1) (ht2_0 : 0 ≤ t2) (ht2_1 : t2 ≤ 1)
    (hdisj12 : ∀ u : E, ‖u‖ = 1 → ¬ (t1 < inner ℝ u w1 ∧ t2 < inner ℝ u w2))
    (hdisj1 : ∀ u : E, ‖u‖ = 1 → ¬ (inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 ∧ t1 < inner ℝ u w1))
    (hdisj2 : ∀ u : E, ‖u‖ = 1 → ¬ (inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 ∧ t2 < inner ℝ u w2)) :
    Real.arccos t1 + Real.arccos t2 ≤ π - thetaTet / 2 := by
  set ψ1 : ℝ := Real.arccos t1
  set ψ2 : ℝ := Real.arccos t2
  have hψ1_0 : 0 ≤ ψ1 := Real.arccos_nonneg t1
  have hψ1_h : ψ1 ≤ π / 2 := by
    dsimp only [ψ1]; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr ht1_0]
  have hψ2_0 : 0 ≤ ψ2 := Real.arccos_nonneg t2
  have hψ2_h : ψ2 ≤ π / 2 := by
    dsimp only [ψ2]; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr ht2_0]
  rcases eq_or_lt_of_le hψ1_0 with h1z | hψ1_p
  · linarith [thetaTet_lt_pi, hψ2_h]
  rcases eq_or_lt_of_le hψ2_0 with h2z | hψ2_p
  · linarith [thetaTet_lt_pi, hψ1_h]
  let b0 : E := (-(2 * Real.sin (thetaTet / 2))⁻¹) • (n1 + n2)
  have ⟨hb0_norm, hb0_in_W0⟩ := wedge_bisector_in_open hn1 hn2 hdot
  have h12 : ψ1 + ψ2 ≤ Real.arccos (inner ℝ w1 w2) :=
    cap_sep_arccos_le hw1 hw2 hψ1_p hψ1_h hψ2_p hψ2_h fun u hu ⟨h1, h2⟩ => by
      rw [Real.cos_arccos (by linarith) ht1_1] at h1
      rw [Real.cos_arccos (by linarith) ht2_1] at h2
      exact hdisj12 u hu ⟨h1, h2⟩
  have h1b : ψ1 + thetaTet / 2 ≤ Real.arccos (inner ℝ w1 b0) :=
    cap_sep_arccos_le hw1 hb0_norm hψ1_p hψ1_h
      (by linarith [thetaTet_pos]) (by linarith [thetaTet_lt_pi]) fun u hu ⟨h1, hb⟩ => by
        rw [Real.cos_arccos (by linarith) ht1_1] at h1
        have hw0 := hb0_in_W0 u hu hb
        exact hdisj1 u hu ⟨hw0.1, hw0.2, h1⟩
  have h2b : ψ2 + thetaTet / 2 ≤ Real.arccos (inner ℝ w2 b0) :=
    cap_sep_arccos_le hw2 hb0_norm hψ2_p hψ2_h
      (by linarith [thetaTet_pos]) (by linarith [thetaTet_lt_pi]) fun u hu ⟨h2, hb⟩ => by
        rw [Real.cos_arccos (by linarith) ht2_1] at h2
        have hw0 := hb0_in_W0 u hu hb
        exact hdisj2 u hu ⟨hw0.1, hw0.2, h2⟩
  have hperim : Real.arccos (inner ℝ w1 w2) + Real.arccos (inner ℝ w1 b0) + Real.arccos (inner ℝ w2 b0) ≤ 2 * π := by
    set α : ℝ := Real.arccos (inner ℝ w1 b0)
    set β : ℝ := Real.arccos (inner ℝ w2 b0)
    set γ : ℝ := Real.arccos (inner ℝ w1 w2)
    have hα0 : 0 ≤ α := Real.arccos_nonneg _; have hαp : α ≤ π := Real.arccos_le_pi _
    have hβ0 : 0 ≤ β := Real.arccos_nonneg _; have hβp : β ≤ π := Real.arccos_le_pi _
    have hγ0 : 0 ≤ γ := Real.arccos_nonneg _; have hγp : γ ≤ π := Real.arccos_le_pi _
    rcases le_or_gt (α + β) π with hle | hgt
    · linarith
    · have hcα : Real.cos α = inner ℝ w1 b0 := Real.cos_arccos (by have := (abs_le.mp (abs_real_inner_le_norm w1 b0)).1; rwa [hw1, hb0_norm, mul_one] at this) (by have := (abs_le.mp (abs_real_inner_le_norm w1 b0)).2; rwa [hw1, hb0_norm, mul_one] at this)
      have hcβ : Real.cos β = inner ℝ w2 b0 := Real.cos_arccos (by have := (abs_le.mp (abs_real_inner_le_norm w2 b0)).1; rwa [hw2, hb0_norm, mul_one] at this) (by have := (abs_le.mp (abs_real_inner_le_norm w2 b0)).2; rwa [hw2, hb0_norm, mul_one] at this)
      have hcγ : Real.cos γ = inner ℝ w1 w2 := Real.cos_arccos (by have := (abs_le.mp (abs_real_inner_le_norm w1 w2)).1; rwa [hw1, hw2, mul_one] at this) (by have := (abs_le.mp (abs_real_inner_le_norm w1 w2)).2; rwa [hw1, hw2, mul_one] at this)
      let p1 : E := w1 - Real.cos α • b0
      let p2 : E := w2 - Real.cos β • b0
      have hp1 : ‖p1‖ = Real.sin α := by
        have hsq : ‖p1‖ ^ 2 = Real.sin α ^ 2 := by
          dsimp only [p1]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            hw1, hb0_norm, inner_smul_right, ← hcα]; linarith [Real.sin_sq_add_cos_sq α]
        nlinarith [norm_nonneg p1, Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαp]
      have hp2 : ‖p2‖ = Real.sin β := by
        have hsq : ‖p2‖ ^ 2 = Real.sin β ^ 2 := by
          dsimp only [p2]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            hw2, hb0_norm, inner_smul_right, ← hcβ]; linarith [Real.sin_sq_add_cos_sq β]
        nlinarith [norm_nonneg p2, Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβp]
      have hcs : -(Real.sin α * Real.sin β) ≤ inner ℝ p1 p2 := by
        have := (abs_le.mp (abs_real_inner_le_norm p1 p2)).1; rwa [hp1, hp2] at this
      have hdot_p : inner ℝ p1 p2 = Real.cos γ - Real.cos α * Real.cos β := by
        have hgen : ∀ (b : E), ‖b‖ = 1 → inner ℝ w1 b = Real.cos α → inner ℝ w2 b = Real.cos β →
            inner ℝ (w1 - Real.cos α • b) (w2 - Real.cos β • b) = Real.cos γ - Real.cos α * Real.cos β := by
          intro b hbnorm h1b' h2b'
          have hb2 : inner ℝ b w2 = Real.cos β := by rw [real_inner_comm w2 b]; exact h2b'
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hbnorm, hb2, h1b', ← hcγ]
          simp only [conj_trivial]; ring
        exact hgen b0 hb0_norm hcα.symm hcβ.symm
      have hcos_ge : Real.cos (2 * π - (α + β)) ≤ Real.cos γ := by
        rw [Real.cos_two_pi_sub, Real.cos_add]; linarith
      have hle_γ : γ ≤ 2 * π - (α + β) := by
        by_contra hlt; push Not at hlt
        have := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0, hγp⟩ hlt
        linarith
      linarith
  linarith

private lemma fCC_cos_sum_le_of_sum_le {ψ1 ψ2 : ℝ}
    (h10 : 0 ≤ ψ1) (h1h : ψ1 ≤ π / 2) (h20 : 0 ≤ ψ2) (h2h : ψ2 ≤ π / 2)
    (hsum : ψ1 + ψ2 ≤ π - thetaTet / 2) :
    fCC (Real.cos ψ1) + fCC (Real.cos ψ2) ≤ 1 / 2 + fCC (1 / √3) := by
  have hf_eq : ∀ ψ ∈ Set.Icc (0 : ℝ) (π / 2), fCC (Real.cos ψ) = (ψ - Real.sin ψ * Real.cos ψ) / π := by
    intro ψ hψ
    unfold fCC
    rw [Real.arccos_cos hψ.1 (by linarith [hψ.2, Real.pi_pos])]
    have hsq : Real.sqrt (1 - Real.cos ψ ^ 2) = Real.sin ψ := by
      have : 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
      rw [this, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, Real.pi_pos]))]
    rw [hsq]; ring
  set g : ℝ → ℝ := fun ψ => (ψ - Real.sin ψ * Real.cos ψ) / π
  have hgd : ∀ ψ : ℝ, HasDerivAt g (2 * Real.sin ψ ^ 2 / π) ψ := by
    intro ψ
    have h1 : HasDerivAt (fun x => Real.sin x * Real.cos x) (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) ψ := by
      convert (Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ) using 1; ring
    convert ((hasDerivAt_id' ψ).sub h1).div_const π using 1
    have := Real.sin_sq_add_cos_sq ψ; field_simp [Real.pi_ne_zero]; linarith
  have hmono_f : MonotoneOn g (Set.Icc (0 : ℝ) (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hgd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hgd x).differentiableAt.differentiableWithinAt
    · intro x _; rw [(hgd x).deriv]; positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgh : g (π / 2) = 1 / 2 := by simp [g, Real.cos_pi_div_two]; field_simp [Real.pi_ne_zero]
  have hg_mid : g (π / 2 - thetaTet / 2) = fCC (1 / √3) := by
    dsimp only [g]
    rw [← hf_eq (π / 2 - thetaTet / 2) ⟨by linarith [thetaTet_lt_pi], by linarith [thetaTet_pos]⟩,
      Real.cos_pi_div_two_sub, sin_half_thetaTet_eq]
  have hordered : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π / 2 → a + b ≤ π - thetaTet / 2 →
      g a + g b ≤ 1 / 2 + fCC (1 / √3) := by
    intro a b ha0 hab hbh hab_sum
    set s : ℝ := a + b
    let φ : ℝ → ℝ := fun t => g (s - t) + g t
    have hφd : ∀ t : ℝ, HasDerivAt φ (2 * (Real.sin t ^ 2 - Real.sin (s - t) ^ 2) / π) t := by
      intro t
      have hsub : HasDerivAt (fun x : ℝ => s - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub s
      have hcomp : HasDerivAt (fun x : ℝ => g (s - x)) (2 * Real.sin (s - t) ^ 2 / π * -1) t :=
        (hgd (s - t)).comp t hsub
      have hadd := hcomp.add (hgd t)
      have hval : 2 * Real.sin (s - t) ^ 2 / π * -1 + 2 * Real.sin t ^ 2 / π =
          2 * (Real.sin t ^ 2 - Real.sin (s - t) ^ 2) / π := by ring
      rw [hval] at hadd; exact hadd
    have hφ_mono : MonotoneOn φ (Set.Icc (s / 2) (min s (π / 2))) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (s / 2) (min s (π / 2)))
      · exact fun x _ => (hφd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hφd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx; rw [(hφd x).deriv]
        have hx_le_s : x ≤ s := le_trans hx.2.le (min_le_left _ _)
        have hx_le_h : x ≤ π / 2 := le_trans hx.2.le (min_le_right _ _)
        have hst_nn : 0 ≤ s - x := by linarith
        have hst_le_x : s - x ≤ x := by linarith [hx.1]
        have hsin_le : Real.sin (s - x) ≤ Real.sin x :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], hx_le_h⟩ hst_le_x
        have hsin_nn : 0 ≤ Real.sin (s - x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hst_nn (by linarith [Real.pi_pos])
        apply div_nonneg _ Real.pi_pos.le
        nlinarith
    have hb_mem : b ∈ Set.Icc (s / 2) (min s (π / 2)) :=
      ⟨by dsimp only [s]; linarith, le_min (by dsimp only [s]; linarith) hbh⟩
    have htop_mem : min s (π / 2) ∈ Set.Icc (s / 2) (min s (π / 2)) :=
      ⟨le_min (by dsimp only [s]; linarith) (by dsimp only [s]; linarith), le_rfl⟩
    have hstep : g a + g b ≤ φ (min s (π / 2)) := by
      have heq : φ b = g a + g b := by dsimp only [φ, s]; rw [add_sub_cancel_right]
      rw [← heq]; exact hφ_mono hb_mem htop_mem hb_mem.2
    rcases le_or_gt s (π / 2) with hle | hgt
    · rw [min_eq_left hle] at hstep
      dsimp only [φ] at hstep; rw [sub_self, hg0, zero_add] at hstep
      have hgs : g s ≤ g (π / 2) := hmono_f ⟨by dsimp only [s]; linarith, hle⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hle
      have hfnn : 0 ≤ fCC (1 / √3) := by
        rw [← hg_mid]
        have hle0 : g 0 ≤ g (π / 2 - thetaTet / 2) :=
          hmono_f ⟨le_rfl, by linarith [Real.pi_pos]⟩
            ⟨by linarith [thetaTet_lt_pi], by linarith [thetaTet_pos]⟩ (by linarith [thetaTet_lt_pi])
        rwa [hg0] at hle0
      linarith [hgh]
    · rw [min_eq_right hgt.le] at hstep
      dsimp only [φ] at hstep
      have hga : g (s - π / 2) ≤ g (π / 2 - thetaTet / 2) :=
        hmono_f ⟨by linarith, by dsimp only [s]; linarith [thetaTet_pos]⟩
          ⟨by linarith [thetaTet_lt_pi], by linarith [thetaTet_pos]⟩ (by dsimp only [s]; linarith)
      linarith [hgh, hg_mid]
  rw [hf_eq ψ1 ⟨h10, h1h⟩, hf_eq ψ2 ⟨h20, h2h⟩]
  change g ψ1 + g ψ2 ≤ 1 / 2 + fCC (1 / √3)
  rcases le_total ψ1 ψ2 with hle | hle
  · exact hordered ψ1 ψ2 h10 hle h2h hsum
  · rw [add_comm]; exact hordered ψ2 ψ1 h20 hle h1h (by linarith)

theorem inf_cap_fcc_sum_le {ι : Type*} [DecidableEq ι] (F : Finset ι)
    {n1 n2 : E} (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    {w : ι → E} {t : ι → ℝ}
    (hw : ∀ i ∈ F, ‖w i‖ = 1)
    (ht0 : ∀ i ∈ F, 0 ≤ t i) (ht1 : ∀ i ∈ F, t i ≤ 1)
    (hdisj_W : ∀ i ∈ F, ∀ u : E, ‖u‖ = 1 → ¬ (inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 ∧ t i < inner ℝ u (w i)))
    (hdisj_pair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ u : E, ‖u‖ = 1 → ¬ (t i < inner ℝ u (w i) ∧ t j < inner ℝ u (w j))) :
    ∑ i ∈ F, fCC (t i) ≤ 1 - alphaTet - (1 / 2 - alphaTet) * (1 - rStarTet) := by
  have hsum_sig : ∑ i ∈ F, (1 - t i) / 2 ≤ 1 - alphaTet := by
    let W0 : Set E := { u : E | inner ℝ u n1 < 0 ∧ inner ℝ u n2 < 0 }
    let C : ι → Set E := fun i => { u : E | t i < inner ℝ u (w i) }
    have hmW : MeasurableSet W0 := by
      dsimp only [W0]
      exact (isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E => n1))
        (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
        (isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E => n2))
          (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet
    have hmC : ∀ i ∈ F, MeasurableSet (C i) := fun i _ => by
      dsimp only [C]
      exact (isOpen_lt (continuous_const : Continuous fun _ : E => t i)
        (continuous_id.inner (continuous_const : Continuous fun _ : E => w i))).measurableSet
    let idx := Option ι
    let F' : Finset (Option ι) := insert none (F.image some)
    let A : Option ι → Set E := fun o => match o with | none => W0 | some i => C i
    have hnone_not : (none : Option ι) ∉ F.image some := by simp
    have htot := sigma_sum_le_one F' A
      (fun o ho => by
        rcases Finset.mem_insert.mp ho with rfl | hm
        · exact hmW
        · rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩; exact hmC i hi)
      (by
        intro a ha b hb hab; change Disjoint _ _
        rw [Set.disjoint_left]; intro u ⟨hua, hus⟩ ⟨hub, _⟩
        have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hus
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | hma <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hmb
        · exact hab rfl
        · rcases Finset.mem_image.mp hmb with ⟨j, hj, rfl⟩
          exact hdisj_W j hj u hu1 ⟨hua.1, hua.2, hub⟩
        · rcases Finset.mem_image.mp hma with ⟨i, hi, rfl⟩
          exact hdisj_W i hi u hu1 ⟨hub.1, hub.2, hua⟩
        · rcases Finset.mem_image.mp hma with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hmb with ⟨j, hj, rfl⟩
          exact hdisj_pair i hi j hj (fun h => hab (congrArg some h)) u hu1 ⟨hua, hub⟩)
    rw [Finset.sum_insert hnone_not, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at htot
    have hW_eq : sigma W0 = alphaTet := sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn1 hn2 hdot
    have hC_eq : ∀ i ∈ F, sigma (C i) = (1 - t i) / 2 := fun i hi =>
      sigma_cap_inner_gt (hw i hi) (by linarith [ht0 i hi]) (ht1 i hi)
    rw [show A none = W0 from rfl, hW_eq, Finset.sum_congr rfl fun i hi => hC_eq i hi] at htot
    linarith
  set h : ℝ → ℝ := fun ψ => (ψ - Real.sin ψ * Real.cos ψ) / π - rStarTet * ((1 - Real.cos ψ) / 2)
  have hh_deriv : ∀ ψ : ℝ, HasDerivAt h (Real.sin ψ * ((2 / π) * Real.sin ψ - rStarTet / 2)) ψ := by
    intro ψ
    have h1 : HasDerivAt (fun x => (x - Real.sin x * Real.cos x) / π) (2 * Real.sin ψ ^ 2 / π) ψ := by
      have hm : HasDerivAt (fun x => Real.sin x * Real.cos x) (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) ψ := by
        convert (Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ) using 1; ring
      convert ((hasDerivAt_id' ψ).sub hm).div_const π using 1
      have := Real.sin_sq_add_cos_sq ψ; field_simp [Real.pi_ne_zero]; linarith
    have h2 : HasDerivAt (fun x => rStarTet * ((1 - Real.cos x) / 2)) (rStarTet * (Real.sin ψ / 2)) ψ := by
      have hc : HasDerivAt (fun x => (1 - Real.cos x) / 2) (Real.sin ψ / 2) ψ := by
        convert ((hasDerivAt_const ψ (1 : ℝ)).sub (Real.hasDerivAt_cos ψ)).div_const 2 using 1; ring
      exact hc.const_mul rStarTet
    convert h1.sub h2 using 1; ring
  have hh_zero : h 0 = 0 := by simp [h]
  have hh_star : h psiStarTet = 0 := by
    dsimp only [h, rStarTet]
    have hfc : fCC (Real.cos psiStarTet) = (psiStarTet - Real.sin psiStarTet * Real.cos psiStarTet) / π := by
      unfold fCC
      rw [Real.arccos_cos (by linarith [psiStarTet_gt]) (by linarith [psiStarTet_lt, pi_gt_rat])]
      have hsq : Real.sqrt (1 - Real.cos psiStarTet ^ 2) = Real.sin psiStarTet := by
        have : 1 - Real.cos psiStarTet ^ 2 = Real.sin psiStarTet ^ 2 := by linarith [Real.sin_sq_add_cos_sq psiStarTet]
        rw [this, Real.sqrt_sq (by linarith [sin_psiStarTet_gt])]
      rw [hsq]; ring
    have hden : (1 - Real.cos psiStarTet) / 2 ≠ 0 := by linarith [cos_psiStarTet_lt]
    rw [hfc, div_mul_cancel₀ _ hden, sub_self]
  have hh_half : h (π / 2) = 1 / 2 - rStarTet / 2 := by
    simp [h, Real.cos_pi_div_two]; field_simp [Real.pi_ne_zero]
  have hh_le_zero : ∀ ψ ∈ Set.Icc (0 : ℝ) psiStarTet, h ψ ≤ 0 := by
    set s0 : ℝ := π * rStarTet / 4
    have hs0_nn : 0 ≤ s0 := by
      have hr_nn : 0 ≤ rStarTet := by
        unfold rStarTet
        have hden : 0 < (1 - Real.cos psiStarTet) / 2 := by linarith [cos_psiStarTet_lt]
        have hnum : 0 ≤ fCC (Real.cos psiStarTet) := by
          unfold fCC
          rw [Real.arccos_cos (by linarith [psiStarTet_gt]) (by linarith [psiStarTet_lt, pi_gt_rat])]
          have hsq : Real.sqrt (1 - Real.cos psiStarTet ^ 2) = Real.sin psiStarTet := by
            have : 1 - Real.cos psiStarTet ^ 2 = Real.sin psiStarTet ^ 2 := by linarith [Real.sin_sq_add_cos_sq psiStarTet]
            rw [this, Real.sqrt_sq (by linarith [sin_psiStarTet_gt])]
          rw [hsq]; apply div_nonneg _ Real.pi_pos.le
          nlinarith [psiStarTet_gt, sin_psiStarTet_gt, Real.sin_le_one psiStarTet, cos_psiStarTet_lt]
        exact div_nonneg hnum hden.le
      dsimp only [s0]; positivity
    have hs0_lt_sin : s0 < Real.sin psiStarTet := by
      dsimp only [s0]; have h1 := inf_cap_deriv_pos
      have hpi : 0 < π := Real.pi_pos
      have h2 : (2 / π) * (π * rStarTet / 4) = rStarTet / 2 := by field_simp [hpi.ne']; ring
      have h3 : (2 / π) * (π * rStarTet / 4) < (2 / π) * Real.sin psiStarTet := by linarith
      exact lt_of_mul_lt_mul_left h3 (by positivity)
    have hs0_le1 : s0 ≤ 1 := le_trans hs0_lt_sin.le (Real.sin_le_one _)
    set ψ0 : ℝ := Real.arcsin s0
    have hψ0_0 : 0 ≤ ψ0 := Real.arcsin_nonneg.mpr hs0_nn
    have hψ0_le : ψ0 ≤ psiStarTet := by
      have hps_le : psiStarTet ≤ π / 2 := by unfold psiStarTet; linarith [thetaTet_pos]
      rw [← Real.arcsin_sin (by linarith [psiStarTet_gt, Real.pi_pos]) hps_le]
      exact Real.arcsin_le_arcsin hs0_lt_sin.le
    have hanti : AntitoneOn h (Set.Icc 0 ψ0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 ψ0)
      · exact (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      · exact (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      · intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
        have hsin_le : Real.sin x ≤ s0 := by
          have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hψ0_le, (by unfold psiStarTet; linarith [thetaTet_pos] : psiStarTet ≤ π / 2)]⟩
            ⟨by linarith [hψ0_0, Real.pi_pos], by linarith [hψ0_le, (by unfold psiStarTet; linarith [thetaTet_pos] : psiStarTet ≤ π / 2)]⟩ hx.2.le
          rwa [Real.sin_arcsin (by linarith) hs0_le1] at this
        have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, hψ0_le, psiStarTet_lt, pi_gt_rat])
        have hfac : (2 / π) * Real.sin x - rStarTet / 2 ≤ 0 := by
          dsimp only [s0] at hsin_le; have hpi : 0 < π := Real.pi_pos
          have : (2 / π) * Real.sin x ≤ (2 / π) * (π * rStarTet / 4) := mul_le_mul_of_nonneg_left hsin_le (by positivity)
          have heq : (2 / π) * (π * rStarTet / 4) = rStarTet / 2 := by field_simp [hpi.ne']; ring
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hsin_nn hfac
    have hmono : MonotoneOn h (Set.Icc ψ0 psiStarTet) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ψ0 psiStarTet)
      · exact (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      · exact (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      · intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
        have hsin_ge : s0 ≤ Real.sin x := by
          have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hψ0_0, Real.pi_pos], by linarith [hψ0_le, (by unfold psiStarTet; linarith [thetaTet_pos] : psiStarTet ≤ π / 2)]⟩
            ⟨by linarith [hψ0_0, hx.1, Real.pi_pos], by linarith [hx.2, (by unfold psiStarTet; linarith [thetaTet_pos] : psiStarTet ≤ π / 2)]⟩ hx.1.le
          rwa [Real.sin_arcsin (by linarith) hs0_le1] at this
        have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ0_0, hx.1]) (by linarith [hx.2, psiStarTet_lt, pi_gt_rat])
        have hfac : 0 ≤ (2 / π) * Real.sin x - rStarTet / 2 := by
          dsimp only [s0] at hsin_ge; have hpi : 0 < π := Real.pi_pos
          have : (2 / π) * (π * rStarTet / 4) ≤ (2 / π) * Real.sin x := mul_le_mul_of_nonneg_left hsin_ge (by positivity)
          have heq : (2 / π) * (π * rStarTet / 4) = rStarTet / 2 := by field_simp [hpi.ne']; ring
          linarith
        exact mul_nonneg hsin_nn hfac
    intro ψ hψ
    rcases le_or_gt ψ ψ0 with hle | hgt
    · rw [← hh_zero]; exact hanti ⟨le_rfl, hψ0_0⟩ ⟨hψ.1, hle⟩ hψ.1
    · rw [← hh_star]; exact hmono ⟨hgt.le, hψ.2⟩ ⟨hψ0_le, le_rfl⟩ hψ.2
  have hh_le_half : ∀ ψ ∈ Set.Icc psiStarTet (π / 2), h ψ ≤ 1 / 2 - rStarTet / 2 := by
    have hmono : MonotoneOn h (Set.Icc psiStarTet (π / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc psiStarTet (π / 2))
      · exact (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      · exact (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      · intro x hx; rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
        have hsin_ge : Real.sin psiStarTet ≤ Real.sin x :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [psiStarTet_gt, Real.pi_pos], by unfold psiStarTet; linarith [thetaTet_pos]⟩
            ⟨by linarith [psiStarTet_gt, hx.1, Real.pi_pos], hx.2.le⟩ hx.1.le
        have hsin_nn : 0 ≤ Real.sin x := le_trans (by linarith [sin_psiStarTet_gt]) hsin_ge
        have hfac : 0 ≤ (2 / π) * Real.sin x - rStarTet / 2 := by
          have : (2 / π) * Real.sin psiStarTet ≤ (2 / π) * Real.sin x := mul_le_mul_of_nonneg_left hsin_ge (by positivity)
          linarith [inf_cap_deriv_pos]
        exact mul_nonneg hsin_nn hfac
    intro ψ hψ
    rw [← hh_half]; exact hmono hψ ⟨by unfold psiStarTet; linarith [thetaTet_pos], le_rfl⟩ hψ.2
  have hf_eq : ∀ i ∈ F, fCC (t i) - rStarTet * ((1 - t i) / 2) = h (Real.arccos (t i)) := by
    intro i hi
    set ψ : ℝ := Real.arccos (t i)
    have hψ0 : 0 ≤ ψ := Real.arccos_nonneg _
    have hψh : ψ ≤ π / 2 := by
      dsimp only [ψ]; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr (ht0 i hi)]
    have hcos : Real.cos ψ = t i := Real.cos_arccos (by linarith [ht0 i hi]) (ht1 i hi)
    have hsq : Real.sqrt (1 - t i ^ 2) = Real.sin ψ := by
      have : 1 - t i ^ 2 = Real.sin ψ ^ 2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq ψ]
      rw [this, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [hψh, Real.pi_pos]))]
    dsimp only [h, fCC]; rw [hcos, hsq]; ring
  have hsum_h : ∑ i ∈ F, h (Real.arccos (t i)) ≤ 1 / 2 - rStarTet / 2 := by
    by_cases hex : ∃ i0 ∈ F, psiStarTet < Real.arccos (t i0)
    · rcases hex with ⟨i0, hi0, hgt⟩
      have hother : ∀ j ∈ F.erase i0, h (Real.arccos (t j)) ≤ 0 := by
        intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hne, hjF⟩
        have hsum_ang := disjoint_caps_arccos_sum_le hn1 hn2 hdot (hw i0 hi0) (hw j hjF)
          (ht0 i0 hi0) (ht1 i0 hi0) (ht0 j hjF) (ht1 j hjF)
          (hdisj_pair i0 hi0 j hjF hne.symm) (hdisj_W i0 hi0) (hdisj_W j hjF)
        have hj_le : Real.arccos (t j) ≤ psiStarTet := by unfold psiStarTet at hgt ⊢; linarith
        exact hh_le_zero _ ⟨Real.arccos_nonneg _, hj_le⟩
      have hi0_le : h (Real.arccos (t i0)) ≤ 1 / 2 - rStarTet / 2 :=
        hh_le_half _ ⟨hgt.le, by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr (ht0 i0 hi0)]⟩
      rw [← Finset.add_sum_erase F (fun i => h (Real.arccos (t i))) hi0]
      have hrest : ∑ j ∈ F.erase i0, h (Real.arccos (t j)) ≤ 0 :=
        Finset.sum_nonpos hother
      linarith
    · push Not at hex
      have hall : ∑ i ∈ F, h (Real.arccos (t i)) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hh_le_zero _ ⟨Real.arccos_nonneg _, hex i hi⟩
      linarith [rStarTet_lt]
  have hdiff : ∑ i ∈ F, fCC (t i) - rStarTet * ∑ i ∈ F, (1 - t i) / 2 = ∑ i ∈ F, h (Real.arccos (t i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hf_eq
  have hr_nn : 0 ≤ rStarTet := by
    unfold rStarTet
    have hden : 0 < (1 - Real.cos psiStarTet) / 2 := by linarith [cos_psiStarTet_lt]
    have hnum : 0 ≤ fCC (Real.cos psiStarTet) := by
      unfold fCC
      rw [Real.arccos_cos (by linarith [psiStarTet_gt]) (by linarith [psiStarTet_lt, pi_gt_rat])]
      have hsq : Real.sqrt (1 - Real.cos psiStarTet ^ 2) = Real.sin psiStarTet := by
        have : 1 - Real.cos psiStarTet ^ 2 = Real.sin psiStarTet ^ 2 := by linarith [Real.sin_sq_add_cos_sq psiStarTet]
        rw [this, Real.sqrt_sq (by linarith [sin_psiStarTet_gt])]
      rw [hsq]; apply div_nonneg _ Real.pi_pos.le
      nlinarith [psiStarTet_gt, sin_psiStarTet_gt, Real.sin_le_one psiStarTet, cos_psiStarTet_lt]
    exact div_nonneg hnum hden.le
  have hmul : rStarTet * ∑ i ∈ F, (1 - t i) / 2 ≤ rStarTet * (1 - alphaTet) :=
    mul_le_mul_of_nonneg_left hsum_sig hr_nn
  have hring : (1 / 2 - rStarTet / 2) + rStarTet * (1 - alphaTet) =
      1 - alphaTet - (1 / 2 - alphaTet) * (1 - rStarTet) := by ring
  linarith [hsum_h, hdiff, hmul, hring]


def isCleanEdgePt (P : Set (E × (E ≃ₗᵢ[ℝ] E))) (g0 : E × (E ≃ₗᵢ[ℝ] E)) (k : Fin 6) (t : ℝ) : Prop :=
  t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) ∧
  ∀ g ∈ P, g ≠ g0 → ∀ i : Fin 4,
    RvParam ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - (g.1 + g.2 (tetVert i))‖

lemma tetEdgePt_dist (k : Fin 6) (t1 t2 : ℝ) :
    ‖tetEdgePt k t1 - tetEdgePt k t2‖ = |t1 - t2| := by
  unfold tetEdgePt
  have hdiff : tetVert (tetEdge k).1 + (t1 / (2 * √2)) • (tetVert (tetEdge k).2 - tetVert (tetEdge k).1) -
      (tetVert (tetEdge k).1 + (t2 / (2 * √2)) • (tetVert (tetEdge k).2 - tetVert (tetEdge k).1)) =
      ((t1 - t2) / (2 * √2)) • (tetVert (tetEdge k).2 - tetVert (tetEdge k).1) := by
    rw [sub_div, sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, tetEdge_len k]
  have hs2 : 0 < 2 * √2 := by positivity
  rw [abs_of_pos hs2, div_mul_cancel₀ _ hs2.ne']

lemma tetEdgePt_mem_Ktet {k : Fin 6} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * √2) :
    tetEdgePt k t ∈ Ktet := by
  unfold tetEdgePt
  set u : ℝ := t / (2 * √2)
  have hu0 : 0 ≤ u := div_nonneg ht0 (by positivity)
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr ht1
  have hcomb : tetVert (tetEdge k).1 + u • (tetVert (tetEdge k).2 - tetVert (tetEdge k).1) =
      (1 - u) • tetVert (tetEdge k).1 + u • tetVert (tetEdge k).2 := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hcomb]
  exact Ktet_convex (tetVert_mem_Ktet _) (tetVert_mem_Ktet _) (by linarith) hu0 (by ring)

lemma host_clean_wedge {g0 : E × (E ≃ₗᵢ[ℝ] E)} {k : Fin 6} {t : ℝ}
    (ht : t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam)) :
    ∃ n1 n2 : E, ‖n1‖ = 1 ∧ ‖n2‖ = 1 ∧ inner ℝ n1 n2 = -Real.cos thetaTet ∧
      ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
        (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n1 ≤ 0 ∧
          inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n2 ≤ 0) ∧
        (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n1 < 0 ∧
          inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n2 < 0) := by
  rcases exists_td_map_edge_to_zero k with ⟨Q, hQK, _, hQ1, hQ2⟩
  let R : E ≃ₗᵢ[ℝ] E := g0.2.symm.trans Q
  refine ⟨R.symm (tetFaceNormal 2), R.symm (tetFaceNormal 3),
    by rw [R.symm.norm_map]; exact tetFaceNormal_norm 2,
    by rw [R.symm.norm_map]; exact tetFaceNormal_norm 3,
    by rw [R.symm.inner_map_map]; exact tetFaceNormal_inner_ne (by decide), ?_⟩
  intro y hy
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hQp : Q (tetEdgePt k t) = tetEdgePt 0 t := by
    unfold tetEdgePt; rw [map_add, map_smul, map_sub, hQ1, hQ2]; rfl
  have harg : R (y - g0.1) = tetEdgePt 0 t + R (y - p) := by
    dsimp only [R, p]
    rw [show y - g0.1 = g0.2 (tetEdgePt k t) + (y - (g0.1 + g0.2 (tetEdgePt k t))) by abel,
      map_add, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      g0.2.symm_apply_apply, hQp]
  have hy' : R (y - g0.1) ∈ Metric.ball (tetEdgePt 0 t) ((1 + s5Param) * rLocParam) := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [harg, add_sub_cancel_left, R.norm_map]; exact hy
  have hiff := canonical_edge_ball_Ktet_iff ht hy'
  have hinner_eq : ∀ f ∈ ({2, 3} : Finset (Fin 4)),
      tetFaceVal f (R (y - g0.1)) - 1 = √3 * inner ℝ (y - p) (R.symm (tetFaceNormal f)) := by
    intro f hf
    have h1 : tetFaceVal f (tetEdgePt 0 t) = 1 := by
      have hp0 : tetEdgePt 0 t = !₂[1, 1 - t / √2, 1 - t / √2] := by
        have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        unfold tetEdgePt; ext i; fin_cases i
        · simp [tetEdge, tetVert]
        · simp [tetEdge, tetVert]; field_simp [hs2]; ring
        · simp [tetEdge, tetVert]; field_simp [hs2]; ring
      rw [hp0]; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp [tetFaceVal]
    rw [← h1, harg, tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_add_left,
      ← R.inner_map_map (y - p) (R.symm (tetFaceNormal f)), R.apply_symm_apply]; ring
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsetK : Ktet = Q.toHomeomorph ⁻¹' Ktet := by ext z; exact (hQK z).symm
  constructor
  · rw [rigidBody_mem_iff, ← hQK (g0.2.symm (y - g0.1))]
    change R (y - g0.1) ∈ Ktet ↔ _
    rw [hiff.1]
    have h2 := hinner_eq 2 (by simp); have h3 := hinner_eq 3 (by simp)
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  · rw [interior_rigidBody_mem_iff]
    conv_lhs => rw [hsetK, ← Q.toHomeomorph.preimage_interior]
    change R (y - g0.1) ∈ interior Ktet ↔ _
    rw [hiff.2]
    have h2 := hinner_eq 2 (by simp); have h3 := hinner_eq 3 (by simp)
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma clean_pt_not_mem_interior_other {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg : g ∈ P) (hne : g ≠ g0)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t) :
    g0.1 + g0.2 (tetEdgePt k t) ∉ interior (rigidBody g) := by
  intro hp_int
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hp_clos : p ∈ closure (interior (rigidBody g0)) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨g0.1 + g0.2 ((1 - δ) • tetEdgePt k t), ?_, ?_⟩
    · rw [interior_rigidBody_mem_iff]
      have harg : g0.2.symm (g0.1 + g0.2 ((1 - δ) • tetEdgePt k t) - g0.1) = (1 - δ) • tetEdgePt k t := by
        rw [show g0.1 + g0.2 ((1 - δ) • tetEdgePt k t) - g0.1 = g0.2 ((1 - δ) • tetEdgePt k t) by abel,
          g0.2.symm_apply_apply]
      rw [harg, interior_Ktet_eq, Set.mem_ofPred_eq]; intro f
      rw [tetFaceVal_eq_inner, inner_smul_left]; simp only [conj_trivial]
      have hmK : √3 * inner ℝ (tetEdgePt k t) (tetFaceNormal f) ≤ 1 := by
        rw [← tetFaceVal_eq_inner]
        exact (mem_Ktet_iff _).mp (tetEdgePt_mem_Ktet
          (by linarith [hclean.1.1, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
          (by linarith [hclean.1.2, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])) f
      have hmul : (1 - δ) * (√3 * inner ℝ (tetEdgePt k t) (tetFaceNormal f)) ≤ 1 - δ := by
        simpa using mul_le_mul_of_nonneg_left hmK (by linarith : 0 ≤ 1 - δ)
      have hcomm : √3 * ((1 - δ) * inner ℝ (tetEdgePt k t) (tetFaceNormal f)) =
          (1 - δ) * (√3 * inner ℝ (tetEdgePt k t) (tetFaceNormal f)) := by ring
      linarith
    · rw [dist_eq_norm]
      have hdiff : p - (g0.1 + g0.2 ((1 - δ) • tetEdgePt k t)) = g0.2 (δ • tetEdgePt k t) := by
        dsimp only [p]; rw [sub_smul, one_smul, map_sub]; abel
      rw [hdiff, g0.2.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      have hpn : ‖tetEdgePt k t‖ ≤ √3 := by
        have := Ktet_subset_closedBall_sqrt3 (tetEdgePt_mem_Ktet (k := k) (t := t)
          (by linarith [hclean.1.1, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
          (by linarith [hclean.1.2, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)]))
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hδe : δ ≤ ε / 4 := min_le_right _ _
      have hmul_le : δ * ‖tetEdgePt k t‖ ≤ (ε / 4) * √3 :=
        mul_le_mul hδe hpn (norm_nonneg _) (by linarith)
      nlinarith [sqrt_three_lt]
  rcases Metric.isOpen_iff.mp isOpen_interior p hp_int with ⟨ε, hε, hball⟩
  rcases Metric.mem_closure_iff.mp hp_clos ε hε with ⟨y, hy0, hyd⟩
  exact Set.disjoint_left.mp (hP hg hg0 hne) (hball (by simpa [dist_comm] using hyd)) hy0

lemma neighbor_clean_wedge {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg : g ∈ P) (hne : g ≠ g0)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (hhit : (rigidBody g ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam).Nonempty) :
    ∃ (n1 n2 q0 : E), ‖n1‖ = 1 ∧ ‖n2‖ = 1 ∧ inner ℝ n1 n2 = -Real.cos thetaTet ∧
      (∀ y : E, inner ℝ (y - q0) n1 = 0 → inner ℝ (y - q0) n2 = 0 →
        ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖) ∧
      (∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
        (y ∈ rigidBody g ↔ inner ℝ (y - q0) n1 ≤ 0 ∧ inner ℝ (y - q0) n2 ≤ 0) ∧
        (y ∈ interior (rigidBody g) ↔ inner ℝ (y - q0) n1 < 0 ∧ inner ℝ (y - q0) n2 < 0)) := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set p' : E := g.2.symm (p - g.1)
  have hp'_out : p' ∉ interior Ktet := fun hm =>
    clean_pt_not_mem_interior_other hP hg0 hg hne hclean ((interior_rigidBody_mem_iff g p).mpr hm)
  have hvert : ∀ i : Fin 4, kappaParam * rLocParam ≤ ‖p' - tetVert i‖ := by
    intro i
    have h1 := hclean.2 g hg hne i
    have hdist : ‖p' - tetVert i‖ = ‖p - (g.1 + g.2 (tetVert i))‖ := by
      calc ‖p' - tetVert i‖
          = ‖g.2.symm ((p - g.1) - g.2 (tetVert i))‖ := by
            dsimp only [p']; conv_rhs => rw [map_sub, g.2.symm_apply_apply]
        _ = ‖p - (g.1 + g.2 (tetVert i))‖ := by
            rw [g.2.symm.norm_map]; congr 1; abel
    rw [hdist]; unfold RvParam at h1; unfold kappaParam rLocParam; linarith
  have hhit' : (Ktet ∩ Metric.ball p' rLocParam).Nonempty := by
    rcases hhit with ⟨z, hzR, hzB⟩
    refine ⟨g.2.symm (z - g.1), (rigidBody_mem_iff g z).mp hzR, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzB ⊢
    rw [show g.2.symm (z - g.1) - p' = g.2.symm (z - p) by
      dsimp only [p']; rw [← map_sub]; congr 1; abel, g.2.symm.norm_map]
    exact hzB
  rcases Ktet_ball_classification (by unfold rLocParam; norm_num) (by unfold rLocParam; norm_num)
      hp'_out hvert hhit' with ⟨f1, f2, hne12, hcls, hint⟩
  rcases tet_edgeLine_proj f1 f2 hne12 p' with ⟨q0', hq1, hq2, hmin_q⟩
  refine ⟨g.2 (tetFaceNormal f1), g.2 (tetFaceNormal f2), g.1 + g.2 q0',
    by rw [g.2.norm_map]; exact tetFaceNormal_norm f1,
    by rw [g.2.norm_map]; exact tetFaceNormal_norm f2,
    by rw [g.2.inner_map_map]; exact tetFaceNormal_inner_ne hne12, ?_, ?_⟩
  · intro y hy1 hy2
    set y' : E := g.2.symm (y - g.1)
    have hsub : y' - q0' = g.2.symm (y - (g.1 + g.2 q0')) := by
      dsimp only [y']
      conv_rhs => rw [show y - (g.1 + g.2 q0') = (y - g.1) - g.2 q0' by abel, map_sub, g.2.symm_apply_apply]
    have hf1 : tetFaceVal f1 y' = 1 := by
      have h1 : tetFaceVal f1 y' - tetFaceVal f1 q0' = √3 * inner ℝ (y' - q0') (tetFaceNormal f1) := by
        rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
      rw [hsub, ← g.2.inner_map_map, g.2.apply_symm_apply, hy1, mul_zero] at h1; linarith
    have hf2 : tetFaceVal f2 y' = 1 := by
      have h2 : tetFaceVal f2 y' - tetFaceVal f2 q0' = √3 * inner ℝ (y' - q0') (tetFaceNormal f2) := by
        rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
      rw [hsub, ← g.2.inner_map_map, g.2.apply_symm_apply, hy2, mul_zero] at h2; linarith
    have h1 := hmin_q y' hf1 hf2
    have hd1 : ‖p - (g.1 + g.2 q0')‖ = ‖p' - q0'‖ := by
      calc ‖p - (g.1 + g.2 q0')‖
          = ‖g.2.symm ((p - g.1) - g.2 q0')‖ := by rw [g.2.symm.norm_map]; congr 1; abel
        _ = ‖p' - q0'‖ := by dsimp only [p']; rw [map_sub, g.2.symm_apply_apply]
    have hd2 : ‖p - y‖ = ‖p' - y'‖ := by
      rw [show p' - y' = g.2.symm (p - y) by dsimp only [p', y']; rw [← map_sub]; congr 1; abel, g.2.symm.norm_map]
    rw [hd1, hd2]; exact h1
  · intro y hy
    set y' : E := g.2.symm (y - g.1)
    have hy' : y' ∈ Metric.ball p' rLocParam := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      rw [show y' - p' = g.2.symm (y - p) by dsimp only [y', p']; rw [← map_sub]; congr 1; abel, g.2.symm.norm_map]
      exact hy
    have hsub : y' - q0' = g.2.symm (y - (g.1 + g.2 q0')) := by
      dsimp only [y']
      conv_rhs => rw [show y - (g.1 + g.2 q0') = (y - g.1) - g.2 q0' by abel, map_sub, g.2.symm_apply_apply]
    have hlin1 : tetFaceVal f1 y' - 1 = √3 * inner ℝ (y - (g.1 + g.2 q0')) (g.2 (tetFaceNormal f1)) := by
      rw [← hq1, tetFaceVal_eq_inner, tetFaceVal_eq_inner, ← mul_sub, ← inner_sub_left, hsub,
        ← g.2.inner_map_map, g.2.apply_symm_apply]
    have hlin2 : tetFaceVal f2 y' - 1 = √3 * inner ℝ (y - (g.1 + g.2 q0')) (g.2 (tetFaceNormal f2)) := by
      rw [← hq2, tetFaceVal_eq_inner, tetFaceVal_eq_inner, ← mul_sub, ← inner_sub_left, hsub,
        ← g.2.inner_map_map, g.2.apply_symm_apply]
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · rw [rigidBody_mem_iff, hcls y' hy']; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
    · rw [interior_rigidBody_mem_iff, hint y' hy']; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

lemma sigma_clean_body_ge {g : E × (E ≃ₗᵢ[ℝ] E)} {k : Fin 6} {t s : ℝ} {x : E}
    (ht : t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam))
    (hs_nn : 0 ≤ s) (hs_le : s ≤ s5Param)
    (hx : ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < s * rLocParam) :
    alphaTet - c1Tet * s ≤ sigma { u : E | x + rLocParam • u ∈ interior (rigidBody g) } := by
  set p : E := g.1 + g.2 (tetEdgePt k t)
  rcases host_clean_wedge (g0 := g) ht with ⟨n1, n2, hn1, hn2, hdot, hw⟩
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  let x0 : E := rLocParam⁻¹ • (p - x)
  have hx0_le : ‖x0‖ ≤ s := by
    dsimp only [x0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_le_iff₀ hr_pos, mul_comm]; exact hx.le
  have hsub : ∀ u : E, ‖u‖ = 1 → inner ℝ (u - x0) n1 < 0 ∧ inner ℝ (u - x0) n2 < 0 →
      x + rLocParam • u ∈ interior (rigidBody g) := by
    intro u hu ⟨h1, h2⟩
    have hyB : x + rLocParam • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖(x + rLocParam • u) - p‖ ≤ ‖p - x‖ + rLocParam * ‖u‖ := by
        rw [show (x + rLocParam • u) - p = rLocParam • u - (p - x) by abel]
        have := norm_sub_le (rLocParam • u) (p - x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at this; linarith
      rw [hu, mul_one] at htri; nlinarith
    rw [(hw _ hyB).2]
    have hdiff : (x + rLocParam • u) - p = rLocParam • (u - x0) := by
      dsimp only [x0]; rw [smul_sub, smul_inv_smul₀ hr_pos.ne']; abel
    rw [hdiff, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
    exact ⟨mul_neg_of_pos_of_neg hr_pos h1, mul_neg_of_pos_of_neg hr_pos h2⟩
  have hsin_ge : 1 / 2 ≤ Real.sin (thetaTet / 2) := by
    rw [sin_half_thetaTet_eq]; linarith [inv_sqrt_three_gt]
  exact le_trans (sigma_shifted_open_wedge_ge_acute thetaTet_pos thetaTet_lt_half_pi.le
      hsin_ge hn1 hn2 hdot hs_nn hx0_le) (sigma_mono_on_sphere hsub)

theorem clean_point_mult_le {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    (x : E) {s : ℝ} {M : ℕ} (hs_nn : 0 ≤ s) (hs_le : s ≤ s5Param)
    (hM_gt : 1 < ((M : ℝ) + 1) * (alphaTet - c1Tet * s))
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG : ∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
      ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < s * rLocParam) :
    G.card ≤ M := by
  let A : (E × (E ≃ₗᵢ[ℝ] E)) → Set E := fun g => { u : E | x + rLocParam • u ∈ interior (rigidBody g) }
  have hmA : ∀ g ∈ G, MeasurableSet (A g) := fun g _ =>
    (isOpen_interior.preimage (continuous_const.add (continuous_const_smul rLocParam))).measurableSet
  have hdisj : Set.PairwiseDisjoint (G : Set (E × (E ≃ₗᵢ[ℝ] E))) (fun g => A g ∩ Metric.sphere (0 : E) 1) := by
    intro g1 hg1 g2 hg2 hne; change Disjoint _ _
    rw [Set.disjoint_left]; intro u ⟨hu1, _⟩ ⟨hu2, _⟩
    exact Set.disjoint_left.mp (hP (hG g1 hg1).1 (hG g2 hg2).1 hne) hu1 hu2
  have hsum := sigma_sum_le_one G A hmA hdisj
  have hge : ∀ g ∈ G, alphaTet - c1Tet * s ≤ sigma (A g) := fun g hg => by
    rcases (hG g hg).2 with ⟨k, t, hclean, hdist⟩
    exact sigma_clean_body_ge hclean.1 hs_nn hs_le hdist
  have hcard_mul : (G.card : ℝ) * (alphaTet - c1Tet * s) ≤ 1 := by
    have : (G.card : ℝ) * (alphaTet - c1Tet * s) = ∑ _g ∈ G, (alphaTet - c1Tet * s) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [this]; exact le_trans (Finset.sum_le_sum hge) hsum
  have hpos : 0 < alphaTet - c1Tet * s := by
    have : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    nlinarith
  have hlt : (G.card : ℝ) < (M : ℝ) + 1 := by nlinarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

theorem clean_point_mult_s0_le_five {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P) (x : E)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG : ∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
      ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < rho0Param) : G.card ≤ 5 :=
  clean_point_mult_le hP x (by unfold s0Param; norm_num) (by unfold s0Param s5Param; norm_num)
    (by unfold s0Param; nlinarith [alphaTet_gt, c1Tet_lt]) G hG

theorem clean_point_mult_s1_le_five {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P) (x : E)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG : ∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
      ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < rho1Param) : G.card ≤ 5 :=
  clean_point_mult_le hP x (by unfold s1Param; norm_num) (by unfold s1Param s5Param; norm_num)
    (by unfold s1Param; nlinarith [alphaTet_gt, c1Tet_lt]) G hG

theorem clean_point_mult_s4_le_five {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P) (x : E)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG : ∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
      ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < rho4Param) : G.card ≤ 5 :=
  clean_point_mult_le hP x (by unfold s4Param; norm_num) (by unfold s4Param s5Param; norm_num)
    (by unfold s4Param; nlinarith [alphaTet_gt, c1Tet_lt]) G hG

theorem clean_point_mult_s5_le_41 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P) (x : E)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG : ∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
      ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < rho5Param) : G.card ≤ 41 :=
  clean_point_mult_le hP x (by unfold s5Param; norm_num) le_rfl
    (by unfold s5Param; nlinarith [alphaTet_gt, c1Tet_lt]) G hG


lemma sigma_clean_neighbor_ge {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg : g ∈ P) (hne : g ≠ g0)
    {k : Fin 6} {t ρ s : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (hρ0 : 0 < ρ) (hρ_lt : ρ < rLocParam) (hs_nn : 0 ≤ s)
    {q : E} (hq : q ∈ rigidBody g)
    (hd : ‖q - (g0.1 + g0.2 (tetEdgePt k t))‖ ≤ s * ρ)
    (hs_lt : s * ρ < rLocParam) :
    alphaTet - c1Tet * s ≤ sigma { u : E | (g0.1 + g0.2 (tetEdgePt k t)) + ρ • u ∈ interior (rigidBody g) } := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hhit : (rigidBody g ∩ Metric.ball p rLocParam).Nonempty :=
    ⟨q, hq, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  rcases neighbor_clean_wedge hP hg0 hg hne hclean hhit with
    ⟨n1, n2, q0, hn1, hn2, hdot, _, hcls⟩
  have hqB : q ∈ Metric.ball p rLocParam := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hq12 := (hcls q hqB).1.mp hq
  let x0 : E := ρ⁻¹ • (q - p)
  have hx0_le : ‖x0‖ ≤ s := by
    dsimp only [x0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0),
      inv_mul_le_iff₀ hρ0, mul_comm]; exact hd
  have hsin_ge : 1 / 2 ≤ Real.sin (thetaTet / 2) := by
    rw [sin_half_thetaTet_eq]; linarith [inv_sqrt_three_gt]
  refine le_trans (sigma_shifted_open_wedge_ge_acute thetaTet_pos thetaTet_lt_half_pi.le
      hsin_ge hn1 hn2 hdot hs_nn hx0_le) (sigma_mono_on_sphere fun u hu ⟨h1, h2⟩ => ?_)
  have hyB : p + ρ • u ∈ Metric.ball p rLocParam := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ0, hu, mul_one]; exact hρ_lt
  rw [Set.mem_ofPred_eq, (hcls _ hyB).2]
  have harg : p + ρ • u - q0 = (q - q0) + ρ • (u - x0) := by
    dsimp only [x0]; rw [smul_sub, smul_inv_smul₀ hρ0.ne']; abel
  rw [harg, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  exact ⟨by nlinarith [hq12.1], by nlinarith [hq12.2]⟩

private lemma sigma_neighbor_edgept_ge {n1 n2 q0 p : E} {ρ e : ℝ}
    (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hρ0 : 0 < ρ) (he_nn : 0 ≤ e) (hd : ‖q0 - p‖ ≤ e)
    {S : Set E}
    (hsub : ∀ u : E, ‖u‖ = 1 → inner ℝ (p + ρ • u - q0) n1 < 0 ∧ inner ℝ (p + ρ • u - q0) n2 < 0 →
      p + ρ • u ∈ S) :
    alphaTet - c1Tet * (e / ρ) ≤ sigma { u : E | p + ρ • u ∈ S } := by
  let x0 : E := ρ⁻¹ • (q0 - p)
  have hx0_le : ‖x0‖ ≤ e / ρ := by
    dsimp only [x0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ0),
      inv_mul_eq_div]; exact div_le_div_of_nonneg_right hd hρ0.le
  have hsin_ge : 1 / 2 ≤ Real.sin (thetaTet / 2) := by
    rw [sin_half_thetaTet_eq]; linarith [inv_sqrt_three_gt]
  refine le_trans (sigma_shifted_open_wedge_ge_acute thetaTet_pos thetaTet_lt_half_pi.le
      hsin_ge hn1 hn2 hdot (div_nonneg he_nn hρ0.le) hx0_le)
    (sigma_mono_on_sphere fun u hu ⟨h1, h2⟩ => ?_)
  apply hsub u hu
  have harg : p + ρ • u - q0 = ρ • (u - x0) := by
    dsimp only [x0]; rw [smul_sub, smul_inv_smul₀ hρ0.ne']; abel
  rw [harg, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
  exact ⟨mul_neg_of_pos_of_neg hρ0 h1, mul_neg_of_pos_of_neg hρ0 h2⟩

private lemma neighbor_pure_cap_of_edge_ge {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg : g ∈ P) (hne : g ≠ g0)
    {k : Fin 6} {t_e ρ : ℝ} (hclean : isCleanEdgePt P g0 k t_e)
    (hρ0 : 0 < ρ) (hρ_lt : ρ < rLocParam)
    {n1 n2 q0 : E} (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hmin_q : ∀ y : E, inner ℝ (y - q0) n1 = 0 → inner ℝ (y - q0) n2 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - q0‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - y‖)
    (hcls : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t_e)) rLocParam,
      (y ∈ rigidBody g ↔ inner ℝ (y - q0) n1 ≤ 0 ∧ inner ℝ (y - q0) n2 ≤ 0) ∧
      (y ∈ interior (rigidBody g) ↔ inner ℝ (y - q0) n1 < 0 ∧ inner ℝ (y - q0) n2 < 0))
    (hedge_ge : invSinTet * ρ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - q0‖) :
    ∃ (w : E) (t_cap : ℝ), ‖w‖ = 1 ∧ 0 ≤ t_cap ∧ t_cap ≤ 1 ∧
      (∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t_e)) ρ,
        y ∈ interior (rigidBody g) ↔ t_cap * ρ < inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t_e))) w) ∧
      (∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t_e)) ρ,
        y ∈ rigidBody g → t_cap * ρ ≤ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t_e))) w) := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t_e)
  have hp_out : ¬ (inner ℝ (p - q0) n1 < 0 ∧ inner ℝ (p - q0) n2 < 0) := fun h =>
    clean_pt_not_mem_interior_other hP hg0 hg hne hclean
      ((hcls p (Metric.mem_ball_self (by unfold rLocParam; norm_num))).2.mpr h)
  have hdist_edge : ∀ y : E, inner ℝ (y - q0) n1 = 0 → inner ℝ (y - q0) n2 = 0 →
      ρ / Real.sin thetaTet ≤ ‖p - y‖ := by
    intro y hy1 hy2
    have h1 := hmin_q y hy1 hy2
    have hinv : ρ / Real.sin thetaTet = invSinTet * ρ := by
      have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [sin_thetaTet_eq]; unfold invSinTet; field_simp [hs2]
    linarith
  rcases acute_wedge_pure_cap_of_dist_edge thetaTet_pos thetaTet_lt_half_pi.le hn1 hn2 hdot
      hp_out hdist_edge with hemp | h1_eq | h2_eq
  ·
    refine ⟨-n1, 1, by rw [norm_neg]; exact hn1, by norm_num, le_rfl, ?_, ?_⟩
    · intro y hy
      rw [one_mul]
      have hnot_cap : ¬ (ρ < inner ℝ (y - p) (-n1)) := by
        rw [not_lt]; have hcs := (abs_le.mp (abs_real_inner_le_norm (y - p) (-n1))).2
        rw [norm_neg, hn1, mul_one] at hcs
        rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
      have hnot_int : y ∉ interior (rigidBody g) := by
        intro hm
        have h2 := (hcls y (Metric.ball_subset_ball hρ_lt.le hy)).2.mp hm
        exact hemp y hy h2
      exact ⟨fun h => (hnot_int h).elim, fun h => (hnot_cap h).elim⟩
    · intro y hy hyR
      exfalso
      have hy_clos : y ∈ closure (interior (rigidBody g)) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        set y' : E := g.2.symm (y - g.1)
        have hy'K : y' ∈ Ktet := (rigidBody_mem_iff g y).mp hyR
        let δ : ℝ := min (1 / 2) (ε / 4)
        have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨g.1 + g.2 ((1 - δ) • y'), ?_, ?_⟩
        · rw [interior_rigidBody_mem_iff]
          rw [show g.2.symm (g.1 + g.2 ((1 - δ) • y') - g.1) = (1 - δ) • y' by
            rw [show g.1 + g.2 ((1 - δ) • y') - g.1 = g.2 ((1 - δ) • y') by abel, g.2.symm_apply_apply],
            interior_Ktet_eq, Set.mem_ofPred_eq]
          intro f; rw [tetFaceVal_eq_inner, inner_smul_left]; simp only [conj_trivial]
          have : √3 * inner ℝ y' (tetFaceNormal f) ≤ 1 := by rw [← tetFaceVal_eq_inner]; exact (mem_Ktet_iff _).mp hy'K f
          nlinarith
        · rw [dist_eq_norm]
          have hdiff : y - (g.1 + g.2 ((1 - δ) • y')) = g.2 (δ • y') := by
            dsimp only [y']; rw [sub_smul, one_smul, map_sub, g.2.apply_symm_apply]; abel
          rw [hdiff, g.2.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
          have hyn : ‖y'‖ ≤ √3 := by simpa [Metric.mem_closedBall, dist_zero_right] using Ktet_subset_closedBall_sqrt3 hy'K
          have hδe : δ ≤ ε / 4 := min_le_right _ _; nlinarith [sqrt_three_lt]
      rcases Metric.isOpen_iff.mp Metric.isOpen_ball y hy with ⟨ε, hε, hball⟩
      rcases Metric.mem_closure_iff.mp hy_clos ε hε with ⟨z, hzI, hzd⟩
      have hzB : z ∈ Metric.ball p ρ := hball (by simpa [dist_comm] using hzd)
      exact hemp z hzB ((hcls z (Metric.ball_subset_ball hρ_lt.le hzB)).2.mp hzI)
  ·
    have h1_nn : 0 ≤ inner ℝ (p - q0) n1 := by
      by_contra hlt; push Not at hlt
      exact hp_out ((h1_eq p (Metric.mem_ball_self hρ0)).mpr hlt)
    set d : ℝ := inner ℝ (p - q0) n1
    set t_cap : ℝ := min 1 (d / ρ)
    have ht_nn : 0 ≤ t_cap := le_min (by norm_num) (div_nonneg h1_nn hρ0.le)
    have ht_le1 : t_cap ≤ 1 := min_le_left _ _
    refine ⟨-n1, t_cap, by rw [norm_neg]; exact hn1, ht_nn, ht_le1, ?_, ?_⟩
    · intro y hy
      rw [(hcls y (Metric.ball_subset_ball hρ_lt.le hy)).2, h1_eq y hy]
      have harg : inner ℝ (y - q0) n1 = d - inner ℝ (y - p) (-n1) := by
        rw [show y - q0 = (p - q0) + (y - p) by abel, inner_add_left, inner_neg_right]; ring
      rw [harg]
      have hcs : inner ℝ (y - p) (-n1) < ρ := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm (y - p) (-n1))).2
        rw [norm_neg, hn1, mul_one] at h1
        rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
      rcases le_or_gt ρ d with hbig | hsmall
      · have ht1 : t_cap = 1 := min_eq_left ((one_le_div hρ0).mpr hbig)
        rw [ht1, one_mul]; constructor <;> intro h <;> linarith
      · have htd : t_cap = d / ρ := min_eq_right ((div_lt_one hρ0).mpr hsmall).le
        rw [htd, div_mul_cancel₀ _ hρ0.ne']; constructor <;> intro h <;> linarith
    · intro y hy hyR
      have hy1 : inner ℝ (y - q0) n1 ≤ 0 := ((hcls y (Metric.ball_subset_ball hρ_lt.le hy)).1.mp hyR).1
      have harg : inner ℝ (y - q0) n1 = d - inner ℝ (y - p) (-n1) := by
        rw [show y - q0 = (p - q0) + (y - p) by abel, inner_add_left, inner_neg_right]; ring
      have htm : t_cap * ρ ≤ d := by
        have : t_cap ≤ d / ρ := min_le_right _ _
        exact (le_div_iff₀ hρ0).mp this
      linarith
  ·
    have h2_nn : 0 ≤ inner ℝ (p - q0) n2 := by
      by_contra hlt; push Not at hlt
      exact hp_out ((h2_eq p (Metric.mem_ball_self hρ0)).mpr hlt)
    set d : ℝ := inner ℝ (p - q0) n2
    set t_cap : ℝ := min 1 (d / ρ)
    have ht_nn : 0 ≤ t_cap := le_min (by norm_num) (div_nonneg h2_nn hρ0.le)
    have ht_le1 : t_cap ≤ 1 := min_le_left _ _
    refine ⟨-n2, t_cap, by rw [norm_neg]; exact hn2, ht_nn, ht_le1, ?_, ?_⟩
    · intro y hy
      rw [(hcls y (Metric.ball_subset_ball hρ_lt.le hy)).2, h2_eq y hy]
      have harg : inner ℝ (y - q0) n2 = d - inner ℝ (y - p) (-n2) := by
        rw [show y - q0 = (p - q0) + (y - p) by abel, inner_add_left, inner_neg_right]; ring
      rw [harg]
      have hcs : inner ℝ (y - p) (-n2) < ρ := by
        have h1 := (abs_le.mp (abs_real_inner_le_norm (y - p) (-n2))).2
        rw [norm_neg, hn2, mul_one] at h1
        rw [Metric.mem_ball, dist_eq_norm] at hy; linarith
      rcases le_or_gt ρ d with hbig | hsmall
      · have ht1 : t_cap = 1 := min_eq_left ((one_le_div hρ0).mpr hbig)
        rw [ht1, one_mul]; constructor <;> intro h <;> linarith
      · have htd : t_cap = d / ρ := min_eq_right ((div_lt_one hρ0).mpr hsmall).le
        rw [htd, div_mul_cancel₀ _ hρ0.ne']; constructor <;> intro h <;> linarith
    · intro y hy hyR
      have hy2 : inner ℝ (y - q0) n2 ≤ 0 := ((hcls y (Metric.ball_subset_ball hρ_lt.le hy)).1.mp hyR).2
      have harg : inner ℝ (y - q0) n2 = d - inner ℝ (y - p) (-n2) := by
        rw [show y - q0 = (p - q0) + (y - p) by abel, inner_add_left, inner_neg_right]; ring
      have htm : t_cap * ρ ≤ d := by
        have : t_cap ≤ d / ρ := min_le_right _ _
        exact (le_div_iff₀ hρ0).mp this
      linarith

private lemma sigma_slice_eq_zero {n : E} (hn : ‖n‖ = 1) (c0 : ℝ) :
    sigma { u : E | inner ℝ u n = c0 } = 0 := by
  rcases exists_isometry_map_unit_to_e2 n hn with ⟨R, hRn⟩
  have hpre : { u : E | inner ℝ u n = c0 } = R ⁻¹' { v : E | v 2 = c0 } := by
    ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h := R.inner_map_map u n; rw [hRn, inner_E_eq] at h; simp at h; rw [← h]
  rw [hpre, sigma_preimage_isometry]
  let S : Set E := { v : E | v 2 = c0 }
  have hmS : MeasurableSet S := (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).measurableSet
  let g_ub : ℝ → ℝ := Set.indicator ({c0} : Set ℝ) (fun _ => 2 * π)
  have hg_ae0 : g_ub =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (0 : ℝ → ℝ) := by
    have hnull : volume.restrict (Set.Ioo (-1 : ℝ) 1) ({c0} : Set ℝ) = 0 :=
      le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    exact Set.indicator_of_notMem hz _
  have hg_int : IntegrableOn g_ub (Set.Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_zero).congr hg_ae0.symm
  have hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g_ub z := fun z _ => by
    dsimp only [g_ub]; by_cases hz : z ∈ ({c0} : Set ℝ)
    · rw [Set.indicator_of_mem hz]; positivity
    · rw [Set.indicator_of_notMem hz]
  have hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≤
        ENNReal.ofReal (g_ub z) := by
    intro z _
    by_cases hz : z = c0
    · rw [show g_ub z = 2 * π from Set.indicator_of_mem (Set.mem_singleton_iff.mpr hz) (fun _ => 2 * π)]
      calc (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ))
          ≤ ∫⁻ _φ in Set.Ioo (-π) π, (1 : ℝ≥0∞) := lintegral_mono fun φ => Set.indicator_le_self _ _ _
        _ = volume (Set.Ioo (-π) π) := by rw [setLIntegral_const, one_mul]
        _ = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
    · rw [show g_ub z = 0 from Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hz) (fun _ => 2 * π),
        ENNReal.ofReal_zero]
      have h0 : ∀ φ ∈ Set.Ioo (-π) π, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) = 0 := fun φ _ =>
        Set.indicator_of_notMem (s := S) (fun hm => hz hm) _
      rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
  have hub := sigma_le_of_inner_ub hmS hg_int hg_nn hslice
  have hint0 : ∫ z in Set.Ioo (-1 : ℝ) 1, g_ub z = 0 := by
    rw [integral_congr_ae hg_ae0]; simp only [Pi.zero_apply, integral_zero]
  rw [hint0, zero_div] at hub
  exact le_antisymm hub (by unfold sigma; positivity)

private lemma sigma_pure_cap_ge_of_hit {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg : g ∈ P) (hne : g ≠ g0)
    {k : Fin 6} {t_e ρ d_hit : ℝ} (hclean : isCleanEdgePt P g0 k t_e)
    (hρ0 : 0 < ρ) (hρ_lt : ρ < rLocParam) (hd_nn : 0 ≤ d_hit) (hd_lt : d_hit < ρ)
    (hhit : (rigidBody g ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t_e)) d_hit).Nonempty)
    {n1 n2 q0 : E} (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hmin_q : ∀ y : E, inner ℝ (y - q0) n1 = 0 → inner ℝ (y - q0) n2 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - q0‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - y‖)
    (hcls : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t_e)) rLocParam,
      (y ∈ rigidBody g ↔ inner ℝ (y - q0) n1 ≤ 0 ∧ inner ℝ (y - q0) n2 ≤ 0) ∧
      (y ∈ interior (rigidBody g) ↔ inner ℝ (y - q0) n1 < 0 ∧ inner ℝ (y - q0) n2 < 0))
    (hedge_ge : invSinTet * ρ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t_e)) - q0‖) :
    (1 - d_hit / ρ) / 2 ≤
      sigma { u : E | (g0.1 + g0.2 (tetEdgePt k t_e)) + ρ • u ∈ interior (rigidBody g) } := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t_e)
  rcases neighbor_pure_cap_of_edge_ge hP hg0 hg hne hclean hρ0 hρ_lt hn1 hn2 hdot hmin_q hcls hedge_ge with
    ⟨w, t_cap, hw, ht_nn, ht_le1, hcap_int, hcap_mem⟩
  have ht_lt : t_cap < d_hit / ρ := by
    rcases hhit with ⟨z, hzR, hzB⟩
    have hzB_rho : z ∈ Metric.ball p ρ := Metric.ball_subset_ball hd_lt.le hzB
    have h1 := hcap_mem z hzB_rho hzR
    have hcs : inner ℝ (z - p) w < d_hit := by
      have h2 := (abs_le.mp (abs_real_inner_le_norm (z - p) w)).2
      rw [hw, mul_one] at h2
      rw [Metric.mem_ball, dist_eq_norm] at hzB; linarith
    rw [lt_div_iff₀ hρ0]; linarith
  let Z1 : Set E := { u : E | inner ℝ u n1 = -(inner ℝ (p - q0) n1 / ρ) }
  let Z2 : Set E := { u : E | inner ℝ u n2 = -(inner ℝ (p - q0) n2 / ρ) }
  have hsub : ∀ u : E, ‖u‖ = 1 → d_hit / ρ < inner ℝ u w →
      u ∈ { u : E | p + ρ • u ∈ interior (rigidBody g) } ∪ (Z1 ∪ Z2) := by
    intro u hu huw
    have huw_pos : 0 < inner ℝ u w := lt_of_le_of_lt (div_nonneg hd_nn hρ0.le) huw
    have hle_lim : ∀ n : E, (∀ s : ℝ, s ∈ Set.Ioo (t_cap / inner ℝ u w) 1 →
        inner ℝ (p + (s * ρ) • u - q0) n < 0) → inner ℝ (p + ρ • u - q0) n ≤ 0 := by
      intro n hlt
      by_contra hpos; push Not at hpos
      have hs0_lt1 : t_cap / inner ℝ u w < 1 := (div_lt_one huw_pos).mpr (lt_trans ht_lt huw)
      have hlin : ∀ s : ℝ, inner ℝ (p + (s * ρ) • u - q0) n =
          inner ℝ (p + ρ • u - q0) n - (1 - s) * (ρ * inner ℝ u n) := fun s => by
        rw [show p + (s * ρ) • u - q0 = (p + ρ • u - q0) - ((1 - s) * ρ) • u by
          rw [sub_mul, one_mul, sub_smul]; abel,
          inner_sub_left, inner_smul_left]; simp only [conj_trivial]; ring
      let ε : ℝ := min ((1 - t_cap / inner ℝ u w) / 2)
        (inner ℝ (p + ρ • u - q0) n / (2 * (|ρ * inner ℝ u n| + 1)))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hpos (by positivity))
      have hs_mem : 1 - ε ∈ Set.Ioo (t_cap / inner ℝ u w) 1 := by
        have : ε ≤ (1 - t_cap / inner ℝ u w) / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      have hlt_s := hlt (1 - ε) hs_mem
      rw [hlin (1 - ε), sub_sub_cancel] at hlt_s
      have hbd : ε * (|ρ * inner ℝ u n| + 1) ≤ inner ℝ (p + ρ • u - q0) n / 2 := by
        have hε_le : ε ≤ inner ℝ (p + ρ • u - q0) n / (2 * (|ρ * inner ℝ u n| + 1)) := min_le_right _ _
        have := (le_div_iff₀ (by positivity : 0 < 2 * (|ρ * inner ℝ u n| + 1))).mp hε_le
        linarith
      have hle_abs : ε * (ρ * inner ℝ u n) ≤ ε * |ρ * inner ℝ u n| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      nlinarith
    have hboth : ∀ s ∈ Set.Ioo (t_cap / inner ℝ u w) 1,
        inner ℝ (p + (s * ρ) • u - q0) n1 < 0 ∧ inner ℝ (p + (s * ρ) • u - q0) n2 < 0 := by
      intro s hs
      have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg ht_nn huw_pos.le) hs.1
      have hyB : p + (s * ρ) • u ∈ Metric.ball p ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos hs_pos hρ0), hu, mul_one]; nlinarith [hs.2]
      have hyI : p + (s * ρ) • u ∈ interior (rigidBody g) := by
        rw [hcap_int _ hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
        have h1 := (div_lt_iff₀ huw_pos).mp hs.1
        nlinarith [hρ0]
      exact (hcls _ (Metric.ball_subset_ball hρ_lt.le hyB)).2.mp hyI
    have h1_le : inner ℝ (p + ρ • u - q0) n1 ≤ 0 := hle_lim n1 fun s hs => (hboth s hs).1
    have h2_le : inner ℝ (p + ρ • u - q0) n2 ≤ 0 := hle_lim n2 fun s hs => (hboth s hs).2
    rcases eq_or_lt_of_le h1_le with e1 | lt1
    · right; left; change inner ℝ u n1 = -(inner ℝ (p - q0) n1 / ρ)
      rw [show p + ρ • u - q0 = (p - q0) + ρ • u by abel, inner_add_left, inner_smul_left] at e1
      simp only [conj_trivial] at e1
      field_simp [hρ0.ne']; linarith
    · rcases eq_or_lt_of_le h2_le with e2 | lt2
      · right; right; change inner ℝ u n2 = -(inner ℝ (p - q0) n2 / ρ)
        rw [show p + ρ • u - q0 = (p - q0) + ρ • u by abel, inner_add_left, inner_smul_left] at e2
        simp only [conj_trivial] at e2
        field_simp [hρ0.ne']; linarith
      · left
        have hyB : p + ρ • u ∈ Metric.ball p rLocParam := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hρ0, hu, mul_one]; exact hρ_lt
        exact (hcls _ hyB).2.mpr ⟨lt1, lt2⟩
  have hcap_eq : sigma { u : E | d_hit / ρ < inner ℝ u w } = (1 - d_hit / ρ) / 2 :=
    sigma_cap_inner_gt hw (by have := div_nonneg hd_nn hρ0.le; linarith) ((div_lt_one hρ0).mpr hd_lt).le
  have hle_u : sigma { u : E | d_hit / ρ < inner ℝ u w } ≤
      sigma { u : E | p + ρ • u ∈ interior (rigidBody g) } + (sigma Z1 + sigma Z2) := by
    calc sigma { u : E | d_hit / ρ < inner ℝ u w }
        ≤ sigma ({ u : E | p + ρ • u ∈ interior (rigidBody g) } ∪ (Z1 ∪ Z2)) := sigma_mono_on_sphere hsub
      _ ≤ sigma { u : E | p + ρ • u ∈ interior (rigidBody g) } + sigma (Z1 ∪ Z2) := sigma_union_le _ _
      _ ≤ sigma { u : E | p + ρ • u ∈ interior (rigidBody g) } + (sigma Z1 + sigma Z2) :=
          add_le_add le_rfl (sigma_union_le _ _)
  rw [hcap_eq, sigma_slice_eq_zero hn1, sigma_slice_eq_zero hn2, add_zero, add_zero] at hle_u
  exact hle_u

private lemma lintegral_finset_sum_E {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → E → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x : E, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫⁻ x : E, f i x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma clean_dcc_sub_bound {P : Set (E × (E ≃ₗᵢ[ℝ] E))}
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} {k : Fin 6} {t : ℝ}
    (F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ rho5Param) {S_extra : Set E}
    (hmSe : MeasurableSet S_extra)
    (hcov : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ρ, x ∈ rigidBody h → x ∈ S_extra)
    {val : ℝ} (hval_nn : 0 ≤ val)
    (hSe_ub : ∫⁻ x in S_extra, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) ρ x ≤
      ENNReal.ofReal (val * (π ^ 2 * ρ ^ 2))) :
    ENNReal.ofReal ((1 - alphaTet - val) * (π ^ 2 * ρ ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) ρ x := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_void : Set E := (⋃ h ∈ P, rigidBody h)ᶜ
  have hmRB : ∀ h : E × (E ≃ₗᵢ[ℝ] E), MeasurableSet (rigidBody h) := fun h => by
    have hpre : rigidBody h = (fun y => h.2.symm (y - h.1)) ⁻¹' Ktet := by ext y; exact rigidBody_mem_iff h y
    rw [hpre]; exact Ktet_measurable.preimage (h.2.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  set E_fin : Set E := (⋃ h ∈ F_all, rigidBody h)ᶜ
  have hmEfin : MeasurableSet E_fin :=
    (MeasurableSet.biUnion (Finset.countable_toSet F_all) (fun h _ => hmRB h)).compl
  have hEfin_ball_sub : E_fin ∩ Metric.ball p ρ ⊆ E_void := by
    intro x ⟨hxE, hxB⟩ hxU
    rcases Set.mem_iUnion₂.mp hxU with ⟨h, hhP, hxh⟩
    exact hxE (Set.mem_iUnion₂.mpr ⟨h, hF_all_cov h hhP ⟨x, hxh, Metric.ball_subset_ball hρ_le hxB⟩, hxh⟩)
  have hEv_sub_Efin : E_void ⊆ E_fin := by
    intro x hxE hxU
    rcases Set.mem_iUnion₂.mp hxU with ⟨h, hhF, hxh⟩
    exact hxE (Set.mem_iUnion₂.mpr ⟨h, hF_all_P h hhF, hxh⟩)
  let W0_cone : Set E := { u : E | inner ℝ u n0_1 ≤ 0 ∧ inner ℝ u n0_2 ≤ 0 }
  have hmW0 : MeasurableSet W0_cone := by
    dsimp only [W0_cone]
    exact (isClosed_le (continuous_id.inner (continuous_const : Continuous fun _ : E => n0_1))
      (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet.inter
      (isClosed_le (continuous_id.inner (continuous_const : Continuous fun _ : E => n0_2))
        (continuous_const : Continuous fun _ : E => (0 : ℝ))).measurableSet
  have hW0_cone : ∀ c : ℝ, 0 < c → ∀ u, c • u ∈ W0_cone ↔ u ∈ W0_cone := fun c hc u => by
    simp only [W0_cone, Set.mem_ofPred_eq, inner_smul_left, conj_trivial]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  have hW0_sig : sigma W0_cone = alphaTet :=
    sigma_centered_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  have hρ_lt_big : ρ < (1 + s5Param) * rLocParam := by
    unfold rho5Param s5Param rLocParam at hρ_le; unfold s5Param rLocParam; linarith
  let E_b : Set E := E_fin ∩ Metric.ball p ρ
  have hmEb : MeasurableSet E_b := hmEfin.inter Metric.isOpen_ball.measurableSet
  have hball_cover : ∀ x : E,
      dccWeight p ρ x ≤
        Set.indicator E_b (dccWeight p ρ) x +
        Set.indicator { x : E | x - p ∈ W0_cone } (dccWeight p ρ) x +
        Set.indicator S_extra (dccWeight p ρ) x := by
    intro x
    by_cases hxB : x ∈ Metric.ball p ρ
    · by_cases hxE : x ∈ E_void
      · rw [Set.indicator_of_mem (show x ∈ E_b from ⟨hEv_sub_Efin hxE, hxB⟩)]
        exact le_trans le_self_add le_self_add
      · rcases Set.mem_iUnion₂.mp (not_not.mp hxE) with ⟨h, hhP, hxh⟩
        by_cases hhg : h = g0
        · subst hhg
          have hxW : x ∈ { x : E | x - p ∈ W0_cone } :=
            (hhost_w x (Metric.ball_subset_ball hρ_lt_big.le hxB)).1.mp hxh
          rw [Set.indicator_of_mem hxW]; exact le_trans le_add_self le_self_add
        · rw [Set.indicator_of_mem (hcov h hhP hhg x hxB hxh)]; exact le_add_self
    · unfold dccWeight; rw [Set.indicator_of_notMem hxB _]; exact bot_le
  have htot := lintegral_mono (μ := volume) hball_cover
  have hmW0_shift : MeasurableSet { x : E | x - p ∈ W0_cone } :=
    hmW0.preimage (continuous_id.sub continuous_const).measurable
  have hmeas1 : Measurable (fun x : E => Set.indicator E_b (dccWeight p ρ) x +
      Set.indicator { x : E | x - p ∈ W0_cone } (dccWeight p ρ) x) :=
    ((measurable_dccWeight p ρ).indicator hmEb).add ((measurable_dccWeight p ρ).indicator hmW0_shift)
  rw [dcc_univ_eq p hρ0,
    lintegral_add_left hmeas1,
    lintegral_add_left ((measurable_dccWeight p ρ).indicator hmEb),
    lintegral_indicator hmEb,
    lintegral_indicator hmW0_shift,
    lintegral_indicator hmSe, dcc_cone_eq hρ0 hmW0 hW0_cone, hW0_sig] at htot
  have hEb_le_Ev : ∫⁻ x in E_b, dccWeight p ρ x ≤ ∫⁻ x in E_void, dccWeight p ρ x :=
    lintegral_mono_set hEfin_ball_sub
  have hα_nn : 0 ≤ alphaTet := by linarith [alphaTet_gt]
  have htot2 : ENNReal.ofReal (π ^ 2 * ρ ^ 2) ≤
      (∫⁻ x in E_void, dccWeight p ρ x) + ENNReal.ofReal ((alphaTet + val) * (π ^ 2 * ρ ^ 2)) := by
    calc ENNReal.ofReal (π ^ 2 * ρ ^ 2)
        ≤ (∫⁻ x in E_b, dccWeight p ρ x) + ENNReal.ofReal (alphaTet * (π ^ 2 * ρ ^ 2)) +
            ENNReal.ofReal (val * (π ^ 2 * ρ ^ 2)) := le_trans htot (add_le_add le_rfl hSe_ub)
      _ ≤ (∫⁻ x in E_void, dccWeight p ρ x) + ENNReal.ofReal (alphaTet * (π ^ 2 * ρ ^ 2)) +
            ENNReal.ofReal (val * (π ^ 2 * ρ ^ 2)) := add_le_add (add_le_add hEb_le_Ev le_rfl) le_rfl
      _ = (∫⁻ x in E_void, dccWeight p ρ x) + ENNReal.ofReal ((alphaTet + val) * (π ^ 2 * ρ ^ 2)) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  rcases le_or_gt (1 - alphaTet - val) 0 with hneg | hpos
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity))]; exact bot_le
  · have hadd : ENNReal.ofReal ((1 - alphaTet - val) * (π ^ 2 * ρ ^ 2)) +
        ENNReal.ofReal ((alphaTet + val) * (π ^ 2 * ρ ^ 2)) ≤
        (∫⁻ x in E_void, dccWeight p ρ x) + ENNReal.ofReal ((alphaTet + val) * (π ^ 2 * ρ ^ 2)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      convert htot2 using 2; ring
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd

private lemma clean_shell_void_ge {P : Set (E × (E ≃ₗᵢ[ℝ] E))}
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} {k : Fin 6} {t : ℝ}
    (F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ rho5Param)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG_cov : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ρ, x ∈ rigidBody h → h ∈ G)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    1 - alphaTet - ∑ h ∈ G, sigma { v : E | (g0.1 + g0.2 (tetEdgePt k t)) + (u * ρ) • v ∈ rigidBody h } ≤
      sigma { v : E | (g0.1 + g0.2 (tetEdgePt k t)) + (u * ρ) • v ∈
        (⋃ h ∈ F_all, rigidBody h)ᶜ ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ρ } := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_fin : Set E := (⋃ h ∈ F_all, rigidBody h)ᶜ
  let W0_cone : Set E := { v : E | inner ℝ v n0_1 ≤ 0 ∧ inner ℝ v n0_2 ≤ 0 }
  have hW0_cone : ∀ c : ℝ, 0 < c → ∀ v, c • v ∈ W0_cone ↔ v ∈ W0_cone := fun c hc v => by
    simp only [W0_cone, Set.mem_ofPred_eq, inner_smul_left, conj_trivial]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  have hW0_sig : sigma W0_cone = alphaTet :=
    sigma_centered_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  have huρ_pos : 0 < u * ρ := mul_pos hu.1 hρ0
  have huρ_lt : u * ρ < ρ := by nlinarith [hu.2]
  have hρ_big : ρ < (1 + s5Param) * rLocParam := by
    unfold rho5Param s5Param rLocParam at hρ_le; unfold s5Param rLocParam; linarith
  have hcov_u : ∀ v : E, ‖v‖ = 1 →
      v ∈ { v : E | p + (u * ρ) • v ∈ E_fin ∩ Metric.ball p ρ } ∪
        (W0_cone ∪ ⋃ h ∈ G, { v : E | p + (u * ρ) • v ∈ rigidBody h }) := by
    intro v hv
    have hyB : p + (u * ρ) • v ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos huρ_pos, hv, mul_one]; exact huρ_lt
    by_cases hyE : p + (u * ρ) • v ∈ E_fin
    · exact Or.inl ⟨hyE, hyB⟩
    · right
      have hyU : p + (u * ρ) • v ∈ ⋃ h ∈ F_all, rigidBody h := not_not.mp hyE
      rcases Set.mem_iUnion₂.mp hyU with ⟨h, hhF, hyh⟩
      by_cases hhg : h = g0
      · subst hhg
        have hW := (hhost_w _ (Metric.ball_subset_ball hρ_big.le hyB)).1.mp hyh
        rw [add_sub_cancel_left] at hW
        exact Or.inl ((hW0_cone (u * ρ) huρ_pos v).mp hW)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨h, hG_cov h (hF_all_P h hhF) hhg _ hyB hyh, hyh⟩)
  have hsum_G_gen : ∀ H : Finset (E × (E ≃ₗᵢ[ℝ] E)),
      sigma (⋃ h ∈ H, { v : E | p + (u * ρ) • v ∈ rigidBody h }) ≤
        ∑ h ∈ H, sigma { v : E | p + (u * ρ) • v ∈ rigidBody h } := by
    intro H
    induction H using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      unfold sigma; have : unitCone ∅ = ∅ := by ext y; simp [unitCone]
      simp [this]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hu_eq : (⋃ h ∈ insert a s, { v : E | p + (u * ρ) • v ∈ rigidBody h }) =
          { v : E | p + (u * ρ) • v ∈ rigidBody a } ∪ ⋃ h ∈ s, { v : E | p + (u * ρ) • v ∈ rigidBody h } := by
        ext v; simp [Finset.mem_insert]
      rw [hu_eq]
      exact le_trans (sigma_union_le _ _) (add_le_add le_rfl ih)
  have h1 : (1 : ℝ) ≤ sigma { v : E | p + (u * ρ) • v ∈ E_fin ∩ Metric.ball p ρ } +
      (alphaTet + ∑ h ∈ G, sigma { v : E | p + (u * ρ) • v ∈ rigidBody h }) := by
    calc (1 : ℝ) = sigma Set.univ := sigma_univ.symm
      _ ≤ sigma ({ v : E | p + (u * ρ) • v ∈ E_fin ∩ Metric.ball p ρ } ∪
            (W0_cone ∪ ⋃ h ∈ G, { v : E | p + (u * ρ) • v ∈ rigidBody h })) :=
          sigma_mono_on_sphere fun v hv _ => hcov_u v hv
      _ ≤ sigma { v : E | p + (u * ρ) • v ∈ E_fin ∩ Metric.ball p ρ } +
            sigma (W0_cone ∪ ⋃ h ∈ G, { v : E | p + (u * ρ) • v ∈ rigidBody h }) := sigma_union_le _ _
      _ ≤ sigma { v : E | p + (u * ρ) • v ∈ E_fin ∩ Metric.ball p ρ } +
            (sigma W0_cone + sigma (⋃ h ∈ G, { v : E | p + (u * ρ) • v ∈ rigidBody h })) :=
          add_le_add le_rfl (sigma_union_le _ _)
      _ ≤ _ := by rw [hW0_sig]; exact add_le_add le_rfl (add_le_add le_rfl (hsum_G_gen G))
  linarith

private lemma clean_wedge_ub_of_e {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 h : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hhP : h ∈ P) (hne : h ≠ g0)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    {n1 n2 q0 : E} (hn1 : ‖n1‖ = 1) (hn2 : ‖n2‖ = 1) (hdot : inner ℝ n1 n2 = -Real.cos thetaTet)
    (hcls : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody h ↔ inner ℝ (y - q0) n1 ≤ 0 ∧ inner ℝ (y - q0) n2 ≤ 0) ∧
      (y ∈ interior (rigidBody h) ↔ inner ℝ (y - q0) n1 < 0 ∧ inner ℝ (y - q0) n2 < 0))
    {ρ' g_lim c_rat : ℝ} (hρ'0 : 0 < ρ') (hρ'_lt : ρ' < rLocParam)
    (hg_le : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0‖ / ρ' ≤ g_lim)
    (hg_lt : g_lim < 2 * √2 / 3) (hcup_le : cUpTet g_lim ≤ c_rat) :
    sigma { v : E | (g0.1 + g0.2 (tetEdgePt k t)) + ρ' • v ∈ rigidBody h } ≤
      alphaTet + c_rat * (‖(g0.1 + g0.2 (tetEdgePt k t)) - q0‖ / ρ') := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hp_out : ¬ (inner ℝ (p - q0) n1 < 0 ∧ inner ℝ (p - q0) n2 < 0) := fun hmem =>
    clean_pt_not_mem_interior_other hP hg0 hhP hne hclean
      ((hcls p (Metric.mem_ball_self hr_pos)).2.mpr hmem)
  let x0 : E := ρ'⁻¹ • (q0 - p)
  have hx0_norm : ‖x0‖ = ‖p - q0‖ / ρ' := by
    dsimp only [x0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ'0), norm_sub_rev, inv_mul_eq_div]
  have hnot_int0 : inner ℝ x0 n1 ≤ 0 ∨ inner ℝ x0 n2 ≤ 0 := by
    have harg : x0 = -(ρ'⁻¹ • (p - q0)) := by dsimp only [x0]; rw [← smul_neg, neg_sub]
    rw [harg, inner_neg_left, inner_neg_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, neg_nonpos]
    have hinv : 0 < ρ'⁻¹ := inv_pos.mpr hρ'0
    rcases not_and_or.mp hp_out with h1 | h2
    · left; exact mul_nonneg hinv.le (not_lt.mp h1)
    · right; exact mul_nonneg hinv.le (not_lt.mp h2)
  have hsub_s : ∀ v : E, ‖v‖ = 1 → v ∈ { v : E | p + ρ' • v ∈ rigidBody h } →
      v ∈ { v : E | inner ℝ (v - x0) n1 ≤ 0 ∧ inner ℝ (v - x0) n2 ≤ 0 } := by
    intro v hv hvm
    have hyB : p + ρ' • v ∈ Metric.ball p rLocParam := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ'0, hv, mul_one]; exact hρ'_lt
    have h12 := (hcls _ hyB).1.mp hvm
    have harg : p + ρ' • v - q0 = ρ' • (v - x0) := by
      dsimp only [x0]; rw [smul_sub, smul_inv_smul₀ hρ'0.ne']; abel
    rw [harg, inner_smul_left, inner_smul_left] at h12; simp only [conj_trivial] at h12
    exact ⟨by nlinarith, by nlinarith⟩
  rcases eq_or_lt_of_le (norm_nonneg (p - q0)) with h0 | hpos
  · have hx0z : x0 = 0 := by rw [← norm_eq_zero, hx0_norm, ← h0, zero_div]
    have hsub0 : ∀ v : E, ‖v‖ = 1 → v ∈ { v : E | p + ρ' • v ∈ rigidBody h } →
        v ∈ { v : E | inner ℝ v n1 ≤ 0 ∧ inner ℝ v n2 ≤ 0 } := fun v hv hvm => by
      simpa [hx0z] using hsub_s v hv hvm
    have h1 := le_trans (sigma_mono_on_sphere hsub0)
      (le_of_eq (sigma_centered_wedge_eq thetaTet_pos thetaTet_lt_pi hn1 hn2 hdot))
    rw [← h0, zero_div, mul_zero, add_zero]; exact h1
  · have hbound := sigma_shifted_wedge_le_tet hn1 hn2 hdot
      (div_pos hpos hρ'0) hg_le hg_lt hx0_norm.le hnot_int0
    have h1 := le_trans (sigma_mono_on_sphere hsub_s) hbound
    have hnn : 0 ≤ ‖p - q0‖ / ρ' := div_nonneg (norm_nonneg _) hρ'0.le
    nlinarith

private lemma clean_pure_infcap_bound {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) {k : Fin 6} {t : ℝ}
    (hclean : isCleanEdgePt P g0 k t)
    (F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ rho5Param)
    (G : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hG_P : ∀ h ∈ G, h ∈ P ∧ h ≠ g0)
    (hG_cov : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ρ, x ∈ rigidBody h → h ∈ G)
    (n1_of n2_of q0_of : (h : E × (E ≃ₗᵢ[ℝ] E)) → h ∈ G → E)
    (hn1_of : ∀ h (hh : h ∈ G), ‖n1_of h hh‖ = 1)
    (hn2_of : ∀ h (hh : h ∈ G), ‖n2_of h hh‖ = 1)
    (hdot_of : ∀ h (hh : h ∈ G), inner ℝ (n1_of h hh) (n2_of h hh) = -Real.cos thetaTet)
    (hmin_of : ∀ h (hh : h ∈ G) (y : E),
      inner ℝ (y - q0_of h hh) (n1_of h hh) = 0 → inner ℝ (y - q0_of h hh) (n2_of h hh) = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_of h hh‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_of : ∀ h (hh : h ∈ G), ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody h ↔ inner ℝ (y - q0_of h hh) (n1_of h hh) ≤ 0 ∧ inner ℝ (y - q0_of h hh) (n2_of h hh) ≤ 0) ∧
      (y ∈ interior (rigidBody h) ↔ inner ℝ (y - q0_of h hh) (n1_of h hh) < 0 ∧ inner ℝ (y - q0_of h hh) (n2_of h hh) < 0))
    (hedge_all : ∀ h (hh : h ∈ G), invSinTet * ρ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_of h hh‖) :
    ENNReal.ofReal (((1 / 2 - alphaTet) * (1 - rStarTet)) * (π ^ 2 * ρ ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) ρ x := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hrho5_lt_r : rho5Param < rLocParam := by unfold rho5Param s5Param rLocParam; norm_num
  have hρ_lt : ρ < rLocParam := lt_of_le_of_lt hρ_le hrho5_lt_r
  have hρ_big : ρ < (1 + s5Param) * rLocParam := by
    unfold rho5Param s5Param rLocParam at hρ_le; unfold s5Param rLocParam; linarith
  have hex_cap : ∀ h (hh : h ∈ G), ∃ (w : E) (t_c : ℝ), ‖w‖ = 1 ∧ 0 ≤ t_c ∧ t_c ≤ 1 ∧
      (∀ y ∈ Metric.ball p ρ, y ∈ interior (rigidBody h) ↔ t_c * ρ < inner ℝ (y - p) w) ∧
      (∀ y ∈ Metric.ball p ρ, y ∈ rigidBody h → t_c * ρ ≤ inner ℝ (y - p) w) := by
    intro h hh
    rcases hG_P h hh with ⟨hhP, hne⟩
    exact neighbor_pure_cap_of_edge_ge hP hg0 hhP hne hclean hρ0 hρ_lt
      (hn1_of h hh) (hn2_of h hh) (hdot_of h hh) (hmin_of h hh) (hcls_of h hh) (hedge_all h hh)
  choose w_c t_c hw_c ht0_c ht1_c hint_c hmem_c using hex_cap
  have hdisj_W : ∀ h (hh : h ∈ G), ∀ u : E, ‖u‖ = 1 →
      ¬ (inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 ∧ t_c h hh < inner ℝ u (w_c h hh)) := by
    intro h hh u hu ⟨h1, h2, h3⟩
    have huw_pos : 0 < inner ℝ u (w_c h hh) := lt_of_le_of_lt (ht0_c h hh) h3
    set s : ℝ := (1 + t_c h hh / inner ℝ u (w_c h hh)) / 2
    have hdiv_lt : t_c h hh / inner ℝ u (w_c h hh) < 1 := (div_lt_one huw_pos).mpr h3
    have hs_gt : t_c h hh / inner ℝ u (w_c h hh) < s := by dsimp only [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (ht0_c h hh) huw_pos.le) hs_gt
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    let y : E := p + (s * ρ) • u
    have hyB : y ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hs_pos hρ0), hu, mul_one]; nlinarith
    have hy0 : y ∈ interior (rigidBody g0) := by
      rw [(hhost_w y (Metric.ball_subset_ball hρ_big.le hyB)).2, add_sub_cancel_left,
        inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      exact ⟨mul_neg_of_pos_of_neg (mul_pos hs_pos hρ0) h1, mul_neg_of_pos_of_neg (mul_pos hs_pos hρ0) h2⟩
    have hyh : y ∈ interior (rigidBody h) := by
      rw [hint_c h hh y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ huw_pos).mp hs_gt; nlinarith
    exact Set.disjoint_left.mp (hP (hG_P h hh).1 hg0 (hG_P h hh).2) hyh hy0
  have hdisj_pair : ∀ h1 (hh1 : h1 ∈ G), ∀ h2 (hh2 : h2 ∈ G), h1 ≠ h2 →
      ∀ u : E, ‖u‖ = 1 → ¬ (t_c h1 hh1 < inner ℝ u (w_c h1 hh1) ∧ t_c h2 hh2 < inner ℝ u (w_c h2 hh2)) := by
    intro h1 hh1 h2 hh2 hne u hu ⟨ha, hb⟩
    have ha_pos : 0 < inner ℝ u (w_c h1 hh1) := lt_of_le_of_lt (ht0_c h1 hh1) ha
    have hb_pos : 0 < inner ℝ u (w_c h2 hh2) := lt_of_le_of_lt (ht0_c h2 hh2) hb
    set m : ℝ := max (t_c h1 hh1 / inner ℝ u (w_c h1 hh1)) (t_c h2 hh2 / inner ℝ u (w_c h2 hh2))
    have hm1 : t_c h1 hh1 / inner ℝ u (w_c h1 hh1) ≤ m := le_max_left _ _
    have hm2 : t_c h2 hh2 / inner ℝ u (w_c h2 hh2) ≤ m := le_max_right _ _
    have hm_lt1 : m < 1 := max_lt ((div_lt_one ha_pos).mpr ha) ((div_lt_one hb_pos).mpr hb)
    have hm_nn : 0 ≤ m := le_trans (div_nonneg (ht0_c h1 hh1) ha_pos.le) hm1
    set s : ℝ := (1 + m) / 2
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    have hm_lt_s : m < s := by dsimp only [s]; linarith
    let y : E := p + (s * ρ) • u
    have hyB : y ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hs_pos hρ0), hu, mul_one]; nlinarith
    have hy1 : y ∈ interior (rigidBody h1) := by
      rw [hint_c h1 hh1 y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ ha_pos).mp (lt_of_le_of_lt hm1 hm_lt_s); nlinarith
    have hy2 : y ∈ interior (rigidBody h2) := by
      rw [hint_c h2 hh2 y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ hb_pos).mp (lt_of_le_of_lt hm2 hm_lt_s); nlinarith
    exact Set.disjoint_left.mp (hP (hG_P h1 hh1).1 (hG_P h2 hh2).1 hne) hy1 hy2
  have hfcc_sum := inf_cap_fcc_sum_le G.attach hn0_1 hn0_2 hdot0
    (w := fun x => w_c x.1 x.2) (t := fun x => t_c x.1 x.2)
    (fun x _ => hw_c x.1 x.2) (fun x _ => ht0_c x.1 x.2) (fun x _ => ht1_c x.1 x.2)
    (fun x _ => hdisj_W x.1 x.2)
    (fun x _ y _ hxy => hdisj_pair x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)))
  let H : { h // h ∈ G } → Set E := fun x => { y : E | t_c x.1 x.2 * ρ ≤ inner ℝ (y - p) (w_c x.1 x.2) }
  have hmH : ∀ x : { h // h ∈ G }, MeasurableSet (H x) := fun x =>
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
  let S_extra : Set E := ⋃ x ∈ G.attach, H x
  have hmSe : MeasurableSet S_extra := Finset.measurableSet_biUnion G.attach fun x _ => hmH x
  have hcovS : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p ρ, x ∈ rigidBody h → x ∈ S_extra := by
    intro h hhP hne x hxB hxh
    have hhG : h ∈ G := hG_cov h hhP hne x hxB hxh
    exact Set.mem_iUnion₂.mpr ⟨⟨h, hhG⟩, Finset.mem_attach G ⟨h, hhG⟩, hmem_c h hhG x hxB hxh⟩
  have hf_nn : ∀ x : { h // h ∈ G }, 0 ≤ fCC (t_c x.1 x.2) := fun x => by
    have hf1 : fCC 1 = 0 := by unfold fCC; simp [Real.arccos_one]
    rw [← hf1]; exact fCC_antitone ⟨ht0_c x.1 x.2, ht1_c x.1 x.2⟩ ⟨by norm_num, le_rfl⟩ (ht1_c x.1 x.2)
  have hSe_ub : ∫⁻ x in S_extra, dccWeight p ρ x ≤
      ENNReal.ofReal ((∑ x ∈ G.attach, fCC (t_c x.1 x.2)) * (π ^ 2 * ρ ^ 2)) := by
    have hsub_ind : ∀ y : E, Set.indicator S_extra (dccWeight p ρ) y ≤
        ∑ x ∈ G.attach, Set.indicator (H x) (dccWeight p ρ) y := by
      intro y; by_cases hy : y ∈ S_extra
      · rw [Set.indicator_of_mem hy]
        rcases Set.mem_iUnion₂.mp hy with ⟨x0, hx0, hy0⟩
        exact le_trans (le_of_eq (Set.indicator_of_mem hy0 _).symm)
          (Finset.single_le_sum (f := fun x => Set.indicator (H x) (dccWeight p ρ) y) (fun _ _ => bot_le) hx0)
      · rw [Set.indicator_of_notMem hy]; exact bot_le
    calc ∫⁻ x in S_extra, dccWeight p ρ x
        = ∫⁻ y, Set.indicator S_extra (dccWeight p ρ) y := (lintegral_indicator hmSe _).symm
      _ ≤ ∫⁻ y, ∑ x ∈ G.attach, Set.indicator (H x) (dccWeight p ρ) y := lintegral_mono hsub_ind
      _ = ∑ x ∈ G.attach, ∫⁻ y, Set.indicator (H x) (dccWeight p ρ) y :=
          lintegral_finset_sum_E G.attach fun x _ => (measurable_dccWeight p ρ).indicator (hmH x)
      _ = ∑ x ∈ G.attach, ENNReal.ofReal (fCC (t_c x.1 x.2) * (π ^ 2 * ρ ^ 2)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_indicator (hmH x), dcc_halfspace_eq (hw_c x.1 x.2) hρ0 (ht0_c x.1 x.2) (ht1_c x.1 x.2)]
      _ = ENNReal.ofReal ((∑ x ∈ G.attach, fCC (t_c x.1 x.2)) * (π ^ 2 * ρ ^ 2)) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hf_nn x) (by positivity)]
  have hb := clean_dcc_sub_bound F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w hρ0 hρ_le hmSe hcovS
    (Finset.sum_nonneg fun x _ => hf_nn x) hSe_ub
  refine le_trans ?_ hb
  apply ENNReal.ofReal_le_ofReal
  have hpi_nn : 0 ≤ π ^ 2 * ρ ^ 2 := by positivity
  nlinarith [hfcc_sum, hpi_nn]

private lemma clean_level1_ball0 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) {k : Fin 6} {t : ℝ}
    (hclean : isCleanEdgePt P g0 k t)
    (F_all F0 : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    (hF0_P : ∀ h ∈ F0, h ∈ P ∧ h ≠ g0)
    (hF0_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho0Param, x ∈ rigidBody h → h ∈ F0)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hc0 : F0.card ≤ 1) :
    ENNReal.ofReal (dS0Rat * (π ^ 2 * rho0Param ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho0Param x := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho0_le5 : rho0Param ≤ rho5Param := by unfold rho0Param rho5Param s0Param s5Param rLocParam; norm_num
  have hpi0_pos : 0 < π ^ 2 * rho0Param ^ 2 := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with h0 | h1
  · have hF0_emp : F0 = ∅ := Finset.card_eq_zero.mp h0
    have hb := clean_dcc_sub_bound F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w
      hrho0_pos hrho0_le5 MeasurableSet.empty
      (fun h hhP hne x hxB hxh => by have := hF0_hit h hhP hne x hxB hxh; rw [hF0_emp] at this; exact (Finset.notMem_empty h this).elim)
      (val := 0) le_rfl (by simp)
    exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [dS0Rat_le_m01, hpi0_pos])) hb
  · rcases Finset.card_eq_one.mp h1 with ⟨g1, hF0_eq⟩
    rcases hF0_P g1 (hF0_eq ▸ Finset.mem_singleton_self g1) with ⟨hg1P, hg1_ne⟩
    let p1 : E := g1.2.symm (p - g1.1)
    have hp1_out : p1 ∉ interior Ktet := fun hm =>
      clean_pt_not_mem_interior_other hP hg0 hg1P hg1_ne hclean ((interior_rigidBody_mem_iff g1 p).mpr hm)
    rcases Ktet_nearest_and_halfspace hp1_out with ⟨_, n1', _, hn1', hsep1, _⟩
    let n1 : E := g1.2 n1'
    have hn1 : ‖n1‖ = 1 := by simpa [n1, g1.2.norm_map] using hn1'
    let H1 : Set E := { x : E | 0 * rho0Param ≤ inner ℝ (x - p) n1 }
    have hmH1 : MeasurableSet H1 :=
      measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
    have hcov1 : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho0Param, x ∈ rigidBody h → x ∈ H1 := by
      intro h hhP hne x hxB hxh
      have hh1 : h = g1 := Finset.mem_singleton.mp (hF0_eq ▸ hF0_hit h hhP hne x hxB hxh)
      rw [hh1] at hxh
      change 0 * rho0Param ≤ inner ℝ (x - p) n1; rw [zero_mul]
      have hxK : g1.2.symm (x - g1.1) ∈ Ktet := (rigidBody_mem_iff g1 x).mp hxh
      have hdot : inner ℝ (x - p) n1 = inner ℝ (g1.2.symm (x - g1.1) - p1) n1' := by
        dsimp only [n1, p1]; rw [← g1.2.symm.inner_map_map, g1.2.symm_apply_apply, ← map_sub]; congr 1; abel
      rw [hdot]; exact le_trans (norm_nonneg _) (hsep1 _ hxK)
    have hH1_ub : ∫⁻ x in H1, dccWeight p rho0Param x ≤ ENNReal.ofReal ((1 / 2) * (π ^ 2 * rho0Param ^ 2)) := by
      rw [dcc_halfspace_eq hn1 hrho0_pos le_rfl (by norm_num)]
      have hf0 : fCC 0 = 1 / 2 := by unfold fCC; simp [Real.arccos_zero]; field_simp [Real.pi_ne_zero]
      rw [hf0]
    have hb := clean_dcc_sub_bound F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w
      hrho0_pos hrho0_le5 hmH1 hcov1 (by norm_num) hH1_ub
    exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [dS0Rat_le_m01, hpi0_pos])) hb

private lemma clean_level2_2a_ball0 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0)
    (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0) (hne12 : g1 ≠ g2)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    (hcov0 : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho0Param, x ∈ rigidBody h → h = g1 ∨ h = g2)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hmin_1 : ∀ y : E, inner ℝ (y - q0_1) n1_1 = 0 → inner ℝ (y - q0_1) n2_1 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hmin_2 : ∀ y : E, inner ℝ (y - q0_2) n1_2 = 0 → inner ℝ (y - q0_2) n2_2 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hfar1 : invSinTet * rho0Param ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖)
    (hfar2 : invSinTet * rho0Param ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖) :
    ENNReal.ofReal (dS0Rat * (π ^ 2 * rho0Param ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho0Param x := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho0_lt : rho0Param < rLocParam := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho0_le5 : rho0Param ≤ rho5Param := by unfold rho0Param rho5Param s0Param s5Param rLocParam; norm_num
  have hpi0_pos : 0 < π ^ 2 * rho0Param ^ 2 := by positivity
  rcases neighbor_pure_cap_of_edge_ge hP hg0 hg1P hg1_ne hclean hrho0_pos hrho0_lt
      hn1_1 hn2_1 hdot_1 hmin_1 hcls_1 hfar1 with ⟨w1, t1, hw1, ht10, ht11, hint1, hmem1⟩
  rcases neighbor_pure_cap_of_edge_ge hP hg0 hg2P hg2_ne hclean hrho0_pos hrho0_lt
      hn1_2 hn2_2 hdot_2 hmin_2 hcls_2 hfar2 with ⟨w2, t2, hw2, ht20, ht21, hint2, hmem2⟩
  have hdisj_W : ∀ (g : E × (E ≃ₗᵢ[ℝ] E)) (hgP : g ∈ P) (hgne : g ≠ g0) (w : E) (tc : ℝ),
      0 ≤ tc → (∀ y ∈ Metric.ball p rho0Param, y ∈ interior (rigidBody g) ↔ tc * rho0Param < inner ℝ (y - p) w) →
      ∀ u : E, ‖u‖ = 1 → ¬ (inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 ∧ tc < inner ℝ u w) := by
    intro g hgP hgne w tc htc0 hintg u hu ⟨h1, h2, h3⟩
    have huw_pos : 0 < inner ℝ u w := lt_of_le_of_lt htc0 h3
    have hdiv_lt : tc / inner ℝ u w < 1 := (div_lt_one huw_pos).mpr h3
    set s : ℝ := (1 + tc / inner ℝ u w) / 2
    have hs_gt : tc / inner ℝ u w < s := by dsimp only [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg htc0 huw_pos.le) hs_gt
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    let y : E := p + (s * rho0Param) • u
    have hyB : y ∈ Metric.ball p rho0Param := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hs_pos hrho0_pos), hu, mul_one]; nlinarith
    have hy0 : y ∈ interior (rigidBody g0) := by
      rw [(hhost_w y (Metric.ball_subset_ball (by unfold rho0Param s0Param s5Param rLocParam; norm_num) hyB)).2,
        add_sub_cancel_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      exact ⟨mul_neg_of_pos_of_neg (mul_pos hs_pos hrho0_pos) h1, mul_neg_of_pos_of_neg (mul_pos hs_pos hrho0_pos) h2⟩
    have hyg : y ∈ interior (rigidBody g) := by
      rw [hintg y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ huw_pos).mp hs_gt; nlinarith
    exact Set.disjoint_left.mp (hP hgP hg0 hgne) hyg hy0
  have hdisj12 : ∀ u : E, ‖u‖ = 1 → ¬ (t1 < inner ℝ u w1 ∧ t2 < inner ℝ u w2) := by
    intro u hu ⟨h1, h2⟩
    have ha_pos : 0 < inner ℝ u w1 := lt_of_le_of_lt ht10 h1
    have hb_pos : 0 < inner ℝ u w2 := lt_of_le_of_lt ht20 h2
    set m : ℝ := max (t1 / inner ℝ u w1) (t2 / inner ℝ u w2)
    have hm1 : t1 / inner ℝ u w1 ≤ m := le_max_left _ _
    have hm2 : t2 / inner ℝ u w2 ≤ m := le_max_right _ _
    have hm_lt1 : m < 1 := max_lt ((div_lt_one ha_pos).mpr h1) ((div_lt_one hb_pos).mpr h2)
    have hm_nn : 0 ≤ m := le_trans (div_nonneg ht10 ha_pos.le) hm1
    set s : ℝ := (1 + m) / 2
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    have hm_lt_s : m < s := by dsimp only [s]; linarith
    let y : E := p + (s * rho0Param) • u
    have hyB : y ∈ Metric.ball p rho0Param := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hs_pos hrho0_pos), hu, mul_one]; nlinarith
    have hy1 : y ∈ interior (rigidBody g1) := by
      rw [hint1 y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ ha_pos).mp (lt_of_le_of_lt hm1 hm_lt_s); nlinarith
    have hy2 : y ∈ interior (rigidBody g2) := by
      rw [hint2 y hyB, add_sub_cancel_left, inner_smul_left]; simp only [conj_trivial]
      have := (div_lt_iff₀ hb_pos).mp (lt_of_le_of_lt hm2 hm_lt_s); nlinarith
    exact Set.disjoint_left.mp (hP hg1P hg2P hne12) hy1 hy2
  have hang := disjoint_caps_arccos_sum_le hn0_1 hn0_2 hdot0 hw1 hw2 ht10 ht11 ht20 ht21
    hdisj12 (hdisj_W g1 hg1P hg1_ne w1 t1 ht10 hint1) (hdisj_W g2 hg2P hg2_ne w2 t2 ht20 hint2)
  have hfcc_le : fCC t1 + fCC t2 ≤ 1 / 2 + fCC (1 / √3) := by
    have h1 := fCC_cos_sum_le_of_sum_le (Real.arccos_nonneg t1)
      (by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr ht10])
      (Real.arccos_nonneg t2)
      (by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.arcsin_nonneg.mpr ht20]) hang
    rwa [Real.cos_arccos (by linarith) ht11, Real.cos_arccos (by linarith) ht21] at h1
  let H1 : Set E := { x : E | t1 * rho0Param ≤ inner ℝ (x - p) w1 }
  let H2 : Set E := { x : E | t2 * rho0Param ≤ inner ℝ (x - p) w2 }
  have hmH1 : MeasurableSet H1 := measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hmH2 : MeasurableSet H2 := measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hcov2 : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho0Param, x ∈ rigidBody h → x ∈ H1 ∪ H2 := by
    intro h hhP hne x hxB hxh
    rcases hcov0 h hhP hne x hxB hxh with rfl | rfl
    · exact Or.inl (hmem1 x hxB hxh)
    · exact Or.inr (hmem2 x hxB hxh)
  have hf1_nn : 0 ≤ fCC t1 := by
    have hf1 : fCC 1 = 0 := by unfold fCC; simp [Real.arccos_one]
    rw [← hf1]; exact fCC_antitone ⟨ht10, ht11⟩ ⟨by norm_num, le_rfl⟩ ht11
  have hf2_nn : 0 ≤ fCC t2 := by
    have hf1 : fCC 1 = 0 := by unfold fCC; simp [Real.arccos_one]
    rw [← hf1]; exact fCC_antitone ⟨ht20, ht21⟩ ⟨by norm_num, le_rfl⟩ ht21
  have hSe_ub : ∫⁻ x in H1 ∪ H2, dccWeight p rho0Param x ≤
      ENNReal.ofReal ((fCC t1 + fCC t2) * (π ^ 2 * rho0Param ^ 2)) := by
    have hsub_u : ∀ x : E, Set.indicator (H1 ∪ H2) (dccWeight p rho0Param) x ≤
        Set.indicator H1 (dccWeight p rho0Param) x + Set.indicator H2 (dccWeight p rho0Param) x := fun x => by
      by_cases h1 : x ∈ H1
      · rw [Set.indicator_of_mem (Or.inl h1), Set.indicator_of_mem h1]; exact le_self_add
      · by_cases h2 : x ∈ H2
        · rw [Set.indicator_of_mem (Or.inr h2), Set.indicator_of_mem h2]; exact le_add_self
        · rw [Set.indicator_of_notMem (by rintro (h | h) <;> contradiction)]; exact bot_le
    calc ∫⁻ x in H1 ∪ H2, dccWeight p rho0Param x
        = ∫⁻ x, Set.indicator (H1 ∪ H2) (dccWeight p rho0Param) x := (lintegral_indicator (hmH1.union hmH2) _).symm
      _ ≤ ∫⁻ x, (Set.indicator H1 (dccWeight p rho0Param) x + Set.indicator H2 (dccWeight p rho0Param) x) := lintegral_mono hsub_u
      _ = (∫⁻ x in H1, dccWeight p rho0Param x) + (∫⁻ x in H2, dccWeight p rho0Param x) := by
          rw [lintegral_add_left ((measurable_dccWeight p rho0Param).indicator hmH1),
            lintegral_indicator hmH1, lintegral_indicator hmH2]
      _ = ENNReal.ofReal ((fCC t1 + fCC t2) * (π ^ 2 * rho0Param ^ 2)) := by
          rw [dcc_halfspace_eq hw1 hrho0_pos ht10 ht11, dcc_halfspace_eq hw2 hrho0_pos ht20 ht21,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hb := clean_dcc_sub_bound F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w
    hrho0_pos hrho0_le5 (hmH1.union hmH2) hcov2 (by linarith) hSe_ub
  exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [dS0Rat_le_2cap, hfcc_le, hpi0_pos])) hb

private lemma clean_level2_2b_ball1 [DecidableEq (E × (E ≃ₗᵢ[ℝ] E))]
    {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 ga gb : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) (hgaP : ga ∈ P) (hga_ne : ga ≠ g0)
    (hgbP : gb ∈ P) (hgb_ne : gb ≠ g0) (hne_ab : ga ≠ gb)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (F_all F1 : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    (hF1_eq : F1 = {ga, gb})
    (hF1_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho1Param, x ∈ rigidBody h → h ∈ F1)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {n1a n2a q0a : E} (hn1a : ‖n1a‖ = 1) (hn2a : ‖n2a‖ = 1) (hdota : inner ℝ n1a n2a = -Real.cos thetaTet)
    (hclsa : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody ga ↔ inner ℝ (y - q0a) n1a ≤ 0 ∧ inner ℝ (y - q0a) n2a ≤ 0) ∧
      (y ∈ interior (rigidBody ga) ↔ inner ℝ (y - q0a) n1a < 0 ∧ inner ℝ (y - q0a) n2a < 0))
    (hga_near : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0a‖ < invSinTet * rho0Param) :
    ENNReal.ofReal (dS1Rat * (π ^ 2 * rho1Param ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho1Param x := by
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_void : Set E := (⋃ h ∈ P, rigidBody h)ᶜ
  set E_fin : Set E := (⋃ h ∈ F_all, rigidBody h)ᶜ
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hrho1_le5 : rho1Param ≤ rho5Param := by unfold rho1Param rho5Param s1Param s5Param rLocParam; norm_num
  have hpi1_pos : 0 < π ^ 2 * rho1Param ^ 2 := by positivity
  have hmRB : ∀ h : E × (E ≃ₗᵢ[ℝ] E), MeasurableSet (rigidBody h) := fun h => by
    have hpre : rigidBody h = (fun y => h.2.symm (y - h.1)) ⁻¹' Ktet := by ext y; exact rigidBody_mem_iff h y
    rw [hpre]; exact Ktet_measurable.preimage (h.2.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hmEfin : MeasurableSet E_fin :=
    (MeasurableSet.biUnion (Finset.countable_toSet F_all) (fun h _ => hmRB h)).compl
  have hEfin_ball_sub : E_fin ∩ Metric.ball p rho1Param ⊆ E_void := by
    intro x ⟨hxE, hxB⟩ hxU
    rcases Set.mem_iUnion₂.mp hxU with ⟨h, hhP, hxh⟩
    exact hxE (Set.mem_iUnion₂.mpr ⟨h, hF_all_cov h hhP ⟨x, hxh, Metric.ball_subset_ball hrho1_le5 hxB⟩, hxh⟩)
  let pb : E := gb.2.symm (p - gb.1)
  have hpb_out : pb ∉ interior Ktet := fun hm =>
    clean_pt_not_mem_interior_other hP hg0 hgbP hgb_ne hclean ((interior_rigidBody_mem_iff gb p).mpr hm)
  rcases Ktet_nearest_and_halfspace hpb_out with ⟨_, nb', _, hnb', hsepb, _⟩
  let nb : E := gb.2 nb'
  have hnb : ‖nb‖ = 1 := by simpa [nb, gb.2.norm_map] using hnb'
  have hsig_gb : ∀ ρ' : ℝ, 0 < ρ' → sigma { v : E | p + ρ' • v ∈ rigidBody gb } ≤ 1 / 2 := by
    intro ρ' hρ'0
    have hsub_h : { v : E | p + ρ' • v ∈ rigidBody gb } ⊆ { v : E | 0 ≤ inner ℝ v nb } := by
      intro v hv
      have hxK : gb.2.symm (p + ρ' • v - gb.1) ∈ Ktet := (rigidBody_mem_iff gb _).mp hv
      have hdot : ρ' * inner ℝ v nb = inner ℝ (gb.2.symm (p + ρ' • v - gb.1) - pb) nb' := by
        dsimp only [nb, pb]; rw [← gb.2.symm.inner_map_map, gb.2.symm_apply_apply, ← map_sub]
        rw [show p + ρ' • v - gb.1 - (p - gb.1) = ρ' • v by abel, map_smul, inner_smul_left]; simp
      have hge := le_trans (norm_nonneg _) (hsepb _ hxK)
      change 0 ≤ inner ℝ v nb; nlinarith
    have hle1 : sigma { v : E | 0 ≤ inner ℝ v nb } ≤ 1 / 2 := by
      have hdisj_neg : { v : E | 0 ≤ inner ℝ v nb } ⊆ { v : E | 0 < inner ℝ v nb } ∪ { v : E | inner ℝ v nb = 0 } := by
        intro v hv; rcases eq_or_lt_of_le (show 0 ≤ inner ℝ v nb from hv) with e | lt
        · exact Or.inr e.symm
        · exact Or.inl lt
      have h1 := le_trans (sigma_mono hdisj_neg) (sigma_union_le _ _)
      rw [sigma_cap_inner_gt hnb (by norm_num) (by norm_num), sigma_slice_eq_zero hnb 0] at h1
      linarith
    exact le_trans (sigma_mono hsub_h) hle1
  have hsh : ∀ u ∈ Set.Ioo r01Param 1,
      (1 / 2 - 2 * alphaTet) * (1 - r01Param / u) ≤
        sigma { v : E | p + (u * rho1Param) • v ∈ E_fin ∩ Metric.ball p rho1Param } := by
    intro u hu
    have hu0 : 0 < u := lt_trans r01Param_pos hu.1
    have huρ_pos : 0 < u * rho1Param := mul_pos hu0 hrho1_pos
    have huρ_lt : u * rho1Param < rLocParam := by
      have h1 : u * rho1Param < rho1Param := by nlinarith [hu.2]
      have h2 : rho1Param < rLocParam := by unfold rho1Param s1Param rLocParam; norm_num
      linarith
    have hg_le : ‖p - q0a‖ / (u * rho1Param) ≤ gLim1Param := by
      have h1 : ‖p - q0a‖ / (u * rho1Param) ≤ invSinTet * rho0Param / (r01Param * rho1Param) := by
        have hden : r01Param * rho1Param ≤ u * rho1Param := mul_le_mul_of_nonneg_right hu.1.le hrho1_pos.le
        exact le_trans (div_le_div_of_nonneg_right hga_near.le huρ_pos.le)
          (div_le_div_of_nonneg_left (by have := invSinTet_gt; positivity) (mul_pos r01Param_pos hrho1_pos) hden)
      have h2 : invSinTet * rho0Param / (r01Param * rho1Param) = (1 / 2 - 2 * alphaTet) / cUp1Rat := by
        unfold r01Param rho0Param rho1Param
        have h12 : 1 / 2 - 2 * alphaTet ≠ 0 := by linarith [alphaTet_lt]
        have hc1 : cUp1Rat ≠ 0 := by unfold cUp1Rat; norm_num
        have hs0 : s0Param ≠ 0 := by unfold s0Param; norm_num
        have hs1 : s1Param ≠ 0 := by unfold s1Param; norm_num
        have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
        field_simp [h12, hc1, hs0, hs1, hr_pos.ne', his]
      have h3 : (1 / 2 - 2 * alphaTet) / cUp1Rat ≤ gLim1Param := by
        unfold cUp1Rat gLim1Param; rw [div_le_iff₀ (by norm_num)]; linarith [alphaTet_gt]
      linarith
    have hga_ub := clean_wedge_ub_of_e hP hg0 hgaP hga_ne hclean hn1a hn2a hdota hclsa
      huρ_pos huρ_lt hg_le (by unfold gLim1Param; linarith [sqrt_two_gt]) cUpTet_gLim1_le
    have hgb_ub := hsig_gb (u * rho1Param) huρ_pos
    have hsum_F1 : ∑ h ∈ F1, sigma { v : E | p + (u * rho1Param) • v ∈ rigidBody h } ≤
        alphaTet + cUp1Rat * (invSinTet * rho0Param / (u * rho1Param)) + 1 / 2 := by
      rw [hF1_eq, Finset.sum_pair hne_ab]
      have hc1_nn : 0 ≤ cUp1Rat := by unfold cUp1Rat; norm_num
      have hmul : cUp1Rat * (‖p - q0a‖ / (u * rho1Param)) ≤
          cUp1Rat * (invSinTet * rho0Param / (u * rho1Param)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hga_near.le huρ_pos.le) hc1_nn
      linarith
    have hvoid_u := clean_shell_void_ge F_all hF_all_P hn0_1 hn0_2 hdot0 hhost_w
      hrho1_pos hrho1_le5 F1 hF1_hit ⟨hu0, hu.2⟩
    have hrew : cUp1Rat * (invSinTet * rho0Param / (u * rho1Param)) =
        (1 / 2 - 2 * alphaTet) * (r01Param / u) := by
      unfold r01Param rho0Param rho1Param
      have h14 : (1 : ℝ) - alphaTet * 4 ≠ 0 := by linarith [alphaTet_lt]
      have hs1 : s1Param ≠ 0 := by unfold s1Param; norm_num
      have hfrac : (1 / 2 - 2 * alphaTet : ℝ) = (1 - alphaTet * 4) / 2 := by ring
      rw [hfrac]; field_simp [h14, hs1, hr_pos.ne', hu0.ne']
    linarith
  have hdcc := dcc_ge_of_shell_lb hrho1_pos r01Param_pos.le (by linarith [r01Param_lt])
    (by linarith [alphaTet_lt]) (hmEfin.inter Metric.isOpen_ball.measurableSet) hsh
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right dS1Rat_le_m2b hpi1_pos.le))
    (le_trans hdcc (lintegral_mono_set hEfin_ball_sub))

private lemma peel_ratio_id {num den invS r ρp : ℝ}
    (hnum : num ≠ 0) (hden : den ≠ 0) (hinv : invS ≠ 0) (hr : r ≠ 0)
    (hρ : ρp = (invS * num / den) / invS * r) :
    r / ρp = den / num := by
  rw [hρ]; field_simp [hnum, hden, hinv, hr]

private lemma clean_level3_peel {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hhit2 : (rigidBody g2 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho1Param).Nonempty)
    (hhit3 : (rigidBody g3 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho1Param).Nonempty)
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hmin_2 : ∀ y : E, inner ℝ (y - q0_2) n1_2 = 0 → inner ℝ (y - q0_2) n2_2 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hmin_3 : ∀ y : E, inner ℝ (y - q0_3) n1_3 = 0 → inner ℝ (y - q0_3) n2_3 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho1Param)
    (hd23 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖) :
    ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e23Param * rho1Param ∧
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ < e33Param * rho1Param := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hW0_open_sig : sigma { u : E | inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 } = alphaTet :=
    sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  have hpeel4_sum : ∀ (ρp : ℝ), 0 < ρp → ρp < rLocParam →
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g2) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g3) } ≤ 1 := by
    intro ρp _ _
    let S4 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := {g0, g1, g2, g3}
    have hsum := sigma_sum_le_one S4 (fun g => { u : E | p + ρp • u ∈ interior (rigidBody g) })
      (fun g _ => (isOpen_interior.preimage (continuous_const.add (continuous_const_smul ρp))).measurableSet)
      (by
        intro ga hga gb hgb hne; change Disjoint _ _
        rw [Set.disjoint_left]; intro u ⟨hua, _⟩ ⟨hub, _⟩
        have haP : ga ∈ P := by
          have hm := Finset.mem_coe.mp hga; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> assumption
        have hbP : gb ∈ P := by
          have hm := Finset.mem_coe.mp hgb; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> assumption
        exact Set.disjoint_left.mp (hP haP hbP hne) hua hub)
    simp only [S4, Finset.sum_insert (show g0 ∉ ({g1, g2, g3} : Finset _) by simp [hg1_ne.symm, hg2_ne.symm, hg3_ne.symm]),
      Finset.sum_insert (show g1 ∉ ({g2, g3} : Finset _) by simp [h12, h13]), Finset.sum_pair h23] at hsum
    linarith
  have hhost_ge : ∀ (ρp : ℝ), 0 < ρp → ρp < rLocParam →
      alphaTet ≤ sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } := by
    intro ρp hρp0 hρp_lt
    rw [← hW0_open_sig]; refine sigma_mono_on_sphere fun u hu ⟨ha, hb⟩ => ?_
    have hyB : p + ρp • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρp0, hu, mul_one]; unfold s5Param; nlinarith
    rw [Set.mem_ofPred_eq, (hhost_w _ hyB).2, add_sub_cancel_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; exact ⟨mul_neg_of_pos_of_neg hρp0 ha, mul_neg_of_pos_of_neg hρp0 hb⟩
  have hd2_lt : ‖p - q0_2‖ < e23Param * rho1Param := by
    by_contra hge; push Not at hge
    set ρp : ℝ := (e23Param / invSinTet) * rho1Param
    have hρp0 : 0 < ρp := by have := e23Param_gt; have := invSinTet_gt; dsimp only [ρp]; positivity
    have hρp_lt : ρp < rLocParam := by
      dsimp only [ρp]; unfold rho1Param
      have h1' : e23Param / invSinTet * s1Param < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one (by linarith [invSinTet_gt])]
        unfold s1Param; linarith [e23Param_lt, invSinTet_gt]
      nlinarith
    have hrho1_lt : rho1Param < ρp := by
      dsimp only [ρp]
      have : 1 < e23Param / invSinTet := (one_lt_div (by linarith [invSinTet_gt])).mpr (by linarith [e23Param_gt, invSinTet_lt])
      nlinarith
    have hinv_eq : invSinTet * ρp = e23Param * rho1Param := by
      dsimp only [ρp]
      have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
      field_simp [his]
    have hg1_st : alphaTet - c1Tet * (invSinTet * rho1Param / ρp) <
        sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } := by
      have h1' := sigma_neighbor_edgept_ge (p := p) (e := ‖p - q0_1‖) hn1_1 hn2_1 hdot_1 hρp0
        (norm_nonneg _) (by rw [norm_sub_rev]) fun u hu h12' =>
        (hcls_1 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
      have hc1_pos : 0 < c1Tet := by linarith [c1Tet_gt]
      have := div_lt_div_of_pos_right hd1_lt hρp0; nlinarith
    have hg2_ge := sigma_pure_cap_ge_of_hit hP hg0 hg2P hg2_ne hclean hρp0 hρp_lt
      hrho1_pos.le hrho1_lt hhit2 hn1_2 hn2_2 hdot_2 hmin_2 hcls_2 (by linarith only [hge, hinv_eq])
    have hg3_ge := sigma_pure_cap_ge_of_hit hP hg0 hg3P hg3_ne hclean hρp0 hρp_lt
      hrho1_pos.le hrho1_lt hhit3 hn1_3 hn2_3 hdot_3 hmin_3 hcls_3 (by linarith only [hge, hd23, hinv_eq])
    have hexact : 2 * alphaTet - c1Tet * (invSinTet * rho1Param / ρp) + (1 - rho1Param / ρp) = 1 := by
      have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
      have hden : 2 * alphaTet ≠ 0 := by linarith [alphaTet_gt]
      have hnum : 1 + c1Tet * invSinTet ≠ 0 := by have := c1Tet_gt; have := invSinTet_gt; positivity
      have hrat : rho1Param / ρp = (2 * alphaTet) / (1 + c1Tet * invSinTet) :=
        peel_ratio_id hnum hden his hrho1_pos.ne' (by dsimp only [ρp]; unfold e23Param; rfl)
      rw [mul_div_assoc, hrat]; field_simp [hnum]; ring
    linarith only [hpeel4_sum ρp hρp0 hρp_lt, hhost_ge ρp hρp0 hρp_lt, hg1_st, hg2_ge, hg3_ge, hexact]
  refine ⟨hd2_lt, ?_⟩
  by_contra hge; push Not at hge
  set ρp : ℝ := (e33Param / invSinTet) * rho1Param
  have hρp0 : 0 < ρp := by have := e33Param_gt; have := invSinTet_gt; dsimp only [ρp]; positivity
  have hρp_lt : ρp < rLocParam := by
    dsimp only [ρp]; unfold rho1Param
    have h1' : e33Param / invSinTet * s1Param < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith [invSinTet_gt])]
      unfold s1Param; linarith [e33Param_lt, invSinTet_gt]
    nlinarith
  have hrho1_lt : rho1Param < ρp := by
    dsimp only [ρp]
    have : 1 < e33Param / invSinTet := (one_lt_div (by linarith [invSinTet_gt])).mpr (by linarith [e33Param_gt, invSinTet_lt])
    nlinarith
  have hinv_eq : invSinTet * ρp = e33Param * rho1Param := by
    dsimp only [ρp]
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    field_simp [his]
  have hg1_st : alphaTet - c1Tet * (invSinTet * rho1Param / ρp) <
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } := by
    have h1' := sigma_neighbor_edgept_ge (p := p) (e := ‖p - q0_1‖) hn1_1 hn2_1 hdot_1 hρp0
      (norm_nonneg _) (by rw [norm_sub_rev]) fun u hu h12' =>
      (hcls_1 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
    have hc1_pos : 0 < c1Tet := by linarith [c1Tet_gt]
    have := div_lt_div_of_pos_right hd1_lt hρp0; nlinarith
  have hg2_ge := sigma_neighbor_edgept_ge (p := p) (e := e23Param * rho1Param) hn1_2 hn2_2 hdot_2 hρp0
    (by have := e23Param_gt; positivity) (by rw [norm_sub_rev]; exact hd2_lt.le) fun u hu h12' =>
      (hcls_2 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
  have hg3_ge := sigma_pure_cap_ge_of_hit hP hg0 hg3P hg3_ne hclean hρp0 hρp_lt
    hrho1_pos.le hrho1_lt hhit3 hn1_3 hn2_3 hdot_3 hmin_3 hcls_3 (by linarith only [hge, hinv_eq])
  have hexact : 3 * alphaTet - c1Tet * (invSinTet * rho1Param / ρp) -
      c1Tet * (e23Param * rho1Param / ρp) + (1 - rho1Param / ρp) / 2 = 1 := by
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    have hden : 2 * (3 * alphaTet - 1 / 2) ≠ 0 := by linarith [alphaTet_gt]
    set D : ℝ := 1 + 2 * c1Tet * (invSinTet + e23Param) with hD_def
    have hD : D ≠ 0 := by rw [hD_def]; have := c1Tet_gt; have := invSinTet_gt; have := e23Param_gt; positivity
    have hrat : rho1Param / ρp = (2 * (3 * alphaTet - 1 / 2)) / D :=
      peel_ratio_id hD hden his hrho1_pos.ne' (by dsimp only [ρp]; unfold e33Param; rw [← hD_def])
    rw [mul_div_assoc invSinTet, mul_div_assoc e23Param, hrat]; field_simp [hD]; rw [hD_def]; ring
  linarith only [hpeel4_sum ρp hρp0 hρp_lt, hhost_ge ρp hρp0 hρp_lt, hg1_st, hg2_ge, hg3_ge, hexact]

private lemma clean_level3_ball4 [DecidableEq (E × (E ≃ₗᵢ[ℝ] E))]
    {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (F_all F4 : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    (hF4_eq : F4 = {g1, g2, g3})
    (hF4_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param, x ∈ rigidBody h → h ∈ F4)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hd12 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖)
    (hd23 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖)
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho1Param)
    (hd2_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e23Param * rho1Param)
    (hd3_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ < e33Param * rho1Param) :
    ENNReal.ofReal (dS4Rat * (π ^ 2 * rho4Param ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho4Param x := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_void : Set E := (⋃ h ∈ P, rigidBody h)ᶜ
  set E_fin : Set E := (⋃ h ∈ F_all, rigidBody h)ᶜ
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho4_le5 : rho4Param ≤ rho5Param := by unfold rho4Param rho5Param s4Param s5Param rLocParam; norm_num
  have hpi4_pos : 0 < π ^ 2 * rho4Param ^ 2 := by positivity
  have hmRB : ∀ h : E × (E ≃ₗᵢ[ℝ] E), MeasurableSet (rigidBody h) := fun h => by
    have hpre : rigidBody h = (fun y => h.2.symm (y - h.1)) ⁻¹' Ktet := by ext y; exact rigidBody_mem_iff h y
    rw [hpre]; exact Ktet_measurable.preimage (h.2.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hmEfin : MeasurableSet E_fin :=
    (MeasurableSet.biUnion (Finset.countable_toSet F_all) (fun h _ => hmRB h)).compl
  have hEfin_ball_sub : E_fin ∩ Metric.ball p rho4Param ⊆ E_void := by
    intro x ⟨hxE, hxB⟩ hxU
    rcases Set.mem_iUnion₂.mp hxU with ⟨h, hhP, hxh⟩
    exact hxE (Set.mem_iUnion₂.mpr ⟨h, hF_all_cov h hhP ⟨x, hxh, Metric.ball_subset_ball hrho4_le5 hxB⟩, hxh⟩)
  have hsh : ∀ u ∈ Set.Ioo r04Param 1,
      (1 - 4 * alphaTet) * (1 - r04Param / u) ≤
        sigma { v : E | p + (u * rho4Param) • v ∈ E_fin ∩ Metric.ball p rho4Param } := by
    intro u hu
    have hu0 : 0 < u := lt_trans r04Param_pos hu.1
    have huρ_pos : 0 < u * rho4Param := mul_pos hu0 hrho4_pos
    have huρ_lt : u * rho4Param < rLocParam := by
      have h1' : u * rho4Param < rho4Param := by nlinarith [hu.2]
      have h2' : rho4Param < rLocParam := by unfold rho4Param s4Param rLocParam; norm_num
      linarith
    have hge_ub : e33Param * rho1Param / (u * rho4Param) ≤ gLim4Param := by
      have h1' : e33Param * rho1Param / (u * rho4Param) ≤ e33Param * rho1Param / (r04Param * rho4Param) :=
        div_le_div_of_nonneg_left (by have := e33Param_gt; positivity) (mul_pos r04Param_pos hrho4_pos)
          (mul_le_mul_of_nonneg_right hu.1.le hrho4_pos.le)
      have h2' : e33Param * rho1Param / (r04Param * rho4Param) =
          e33Param / (invSinTet + e23Param + e33Param) * ((1 - 4 * alphaTet) / cUp4Rat) := by
        unfold r04Param rho1Param rho4Param
        have h14 : 1 - 4 * alphaTet ≠ 0 := by linarith [alphaTet_lt]
        have hc4 : cUp4Rat ≠ 0 := by unfold cUp4Rat; norm_num
        have hs1 : s1Param ≠ 0 := by unfold s1Param; norm_num
        have hs4 : s4Param ≠ 0 := by unfold s4Param; norm_num
        have hS3 : invSinTet + e23Param + e33Param ≠ 0 := by linarith [invSinTet_gt, e23Param_gt, e33Param_gt]
        field_simp [h14, hc4, hs1, hs4, hr_pos.ne', hS3]
      have h3' : e33Param / (invSinTet + e23Param + e33Param) * ((1 - 4 * alphaTet) / cUp4Rat) ≤ gLim4Param := by
        have hS3 : 0 < invSinTet + e23Param + e33Param := by linarith [invSinTet_gt, e23Param_gt, e33Param_gt]
        have hc4 : 0 < cUp4Rat := by unfold cUp4Rat; norm_num
        rw [div_mul_div_comm, div_le_iff₀ (mul_pos hS3 hc4)]
        unfold cUp4Rat gLim4Param
        have hnum : e33Param * (1 - 4 * alphaTet) < (2209 / 100) * (1 - 4 * (1959130 / 10000000)) := by
          nlinarith [e33Param_gt, e33Param_lt, alphaTet_gt, alphaTet_lt]
        have hden : (1060660 / 1000000 + 3535 / 1000 + 2207 / 100) * (277 / 1000) <
            (invSinTet + e23Param + e33Param) * (277 / 1000) := by
          nlinarith [invSinTet_gt, e23Param_gt, e33Param_gt]
        nlinarith
      linarith
    have hg1_ub := clean_wedge_ub_of_e hP hg0 hg1P hg1_ne hclean hn1_1 hn2_1 hdot_1 hcls_1 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right (by linarith [hd12, hd23, hd3_lt]) huρ_pos.le) hge_ub)
      (by unfold gLim4Param; linarith [sqrt_two_gt]) cUpTet_gLim4_le
    have hg2_ub := clean_wedge_ub_of_e hP hg0 hg2P hg2_ne hclean hn1_2 hn2_2 hdot_2 hcls_2 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right (by linarith [hd23, hd3_lt]) huρ_pos.le) hge_ub)
      (by unfold gLim4Param; linarith [sqrt_two_gt]) cUpTet_gLim4_le
    have hg3_ub := clean_wedge_ub_of_e hP hg0 hg3P hg3_ne hclean hn1_3 hn2_3 hdot_3 hcls_3 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right hd3_lt.le huρ_pos.le) hge_ub)
      (by unfold gLim4Param; linarith [sqrt_two_gt]) cUpTet_gLim4_le
    have hsum_F4 : ∑ h ∈ F4, sigma { v : E | p + (u * rho4Param) • v ∈ rigidBody h } ≤
        3 * alphaTet + cUp4Rat * ((invSinTet + e23Param + e33Param) * rho1Param / (u * rho4Param)) := by
      rw [hF4_eq, Finset.sum_insert (show g1 ∉ ({g2, g3} : Finset _) by simp [h12, h13]), Finset.sum_pair h23]
      have hc4_nn : 0 ≤ cUp4Rat := by unfold cUp4Rat; norm_num
      have hadd_e : ‖p - q0_1‖ / (u * rho4Param) + ‖p - q0_2‖ / (u * rho4Param) +
          ‖p - q0_3‖ / (u * rho4Param) ≤
          (invSinTet + e23Param + e33Param) * rho1Param / (u * rho4Param) := by
        rw [← add_div, ← add_div]
        have hdist : (invSinTet + e23Param + e33Param) * rho1Param =
            invSinTet * rho1Param + e23Param * rho1Param + e33Param * rho1Param := by ring
        exact div_le_div_of_nonneg_right (by linarith only [hd1_lt, hd2_lt, hd3_lt, hdist]) huρ_pos.le
      have hmul := mul_le_mul_of_nonneg_left hadd_e hc4_nn
      have hdist_c : cUp4Rat * (‖p - q0_1‖ / (u * rho4Param) + ‖p - q0_2‖ / (u * rho4Param) +
          ‖p - q0_3‖ / (u * rho4Param)) =
          cUp4Rat * (‖p - q0_1‖ / (u * rho4Param)) + cUp4Rat * (‖p - q0_2‖ / (u * rho4Param)) +
          cUp4Rat * (‖p - q0_3‖ / (u * rho4Param)) := by ring
      linarith only [hg1_ub, hg2_ub, hg3_ub, hmul, hdist_c]
    have hvoid_u := clean_shell_void_ge F_all hF_all_P hn0_1 hn0_2 hdot0 hhost_w
      hrho4_pos hrho4_le5 F4 hF4_hit ⟨hu0, hu.2⟩
    have hrew : cUp4Rat * ((invSinTet + e23Param + e33Param) * rho1Param / (u * rho4Param)) =
        (1 - 4 * alphaTet) * (r04Param / u) := by
      unfold r04Param rho1Param rho4Param
      have h14 : 1 - 4 * alphaTet ≠ 0 := by linarith [alphaTet_lt]
      have hs4 : s4Param ≠ 0 := by unfold s4Param; norm_num
      field_simp [h14, hs4, hr_pos.ne', hu0.ne']
    have hdist_r : (1 - 4 * alphaTet) * (1 - r04Param / u) =
        (1 - 4 * alphaTet) - (1 - 4 * alphaTet) * (r04Param / u) := by ring
    linarith only [hvoid_u, hsum_F4, hrew, hdist_r]
  have hdcc := dcc_ge_of_shell_lb hrho4_pos r04Param_pos.le (by linarith [r04Param_lt])
    (by linarith [alphaTet_lt]) (hmEfin.inter Metric.isOpen_ball.measurableSet) hsh
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right dS4Rat_le_m3d hpi4_pos.le))
    (le_trans hdcc (lintegral_mono_set hEfin_ball_sub))

private lemma clean_level5_contra {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) {k : Fin 6} {t : ℝ}
    (hclean : isCleanEdgePt P g0 k t)
    (F4 F5 : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF4_sub5 : F4 ⊆ F5)
    (hF5_info : ∀ h ∈ F5, h ∈ P ∧ h ≠ g0 ∧ (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty)
    (hF4_hit : ∀ h ∈ F4, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hc4 : 4 ≤ F4.card) (hc5 : 5 ≤ F5.card) : False := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hW0_open_sig : sigma { u : E | inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 } = alphaTet :=
    sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  rcases Finset.exists_subset_card_eq hc4 with ⟨G4, hG4_sub, hG4_card⟩
  have hG4_sub5 : G4 ⊆ F5 := hG4_sub.trans hF4_sub5
  have hdiff_ne : (F5 \ G4).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hG4_sub5]; omega
  rcases hdiff_ne with ⟨g5, hg5_diff⟩
  rcases Finset.mem_sdiff.mp hg5_diff with ⟨hg5_F5, hg5_not4⟩
  let G5 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := insert g5 G4
  have hex_q : ∀ g ∈ G5, ∃ q : E, q ∈ rigidBody g ∧
      ‖q - p‖ < (if g ∈ G4 then s4Param else s5Param) * rLocParam := by
    intro g hg
    by_cases hg4 : g ∈ G4
    · rcases hF4_hit g (hG4_sub hg4) with ⟨q, hqR, hqB⟩
      rw [Metric.mem_ball, dist_eq_norm] at hqB
      exact ⟨q, hqR, by simpa [hg4, rho4Param] using hqB⟩
    · have hge5 : g = g5 := by
        rcases Finset.mem_insert.mp hg with rfl | h
        · rfl
        · exact (hg4 h).elim
      rcases (hF5_info g5 hg5_F5).2.2 with ⟨q, hqR, hqB⟩
      rw [Metric.mem_ball, dist_eq_norm] at hqB
      rw [hge5]; exact ⟨q, hqR, by simpa [hg5_not4, rho5Param] using hqB⟩
  choose q_of hqR_of hqD_of using hex_q
  let ratio_of : E × (E ≃ₗᵢ[ℝ] E) → ℝ := fun g =>
    if h : g ∈ G5 then ‖q_of g h - p‖ / (if g ∈ G4 then s4Param else s5Param) else 0
  rcases Finset.exists_max_image G5 ratio_of ⟨g5, Finset.mem_insert_self _ _⟩ with ⟨gm, hgm5, hmax⟩
  have hrm_lt : ratio_of gm < rLocParam := by
    simp only [ratio_of, hgm5, ↓reduceDIte]
    have hs_pos : 0 < (if gm ∈ G4 then s4Param else s5Param) := by
      split_ifs <;> [unfold s4Param; unfold s5Param] <;> norm_num
    exact (div_lt_iff₀ hs_pos).mpr (by rw [mul_comm]; exact hqD_of gm hgm5)
  have hrm_nn : 0 ≤ ratio_of gm := by
    simp only [ratio_of, hgm5, ↓reduceDIte]
    have hs_pos : 0 < (if gm ∈ G4 then s4Param else s5Param) := by
      split_ifs <;> [unfold s4Param; unfold s5Param] <;> norm_num
    exact div_nonneg (norm_nonneg _) hs_pos.le
  set ρm : ℝ := (ratio_of gm + rLocParam) / 2
  have hρm_pos : 0 < ρm := by dsimp only [ρm]; linarith
  have hρm_lt : ρm < rLocParam := by dsimp only [ρm]; linarith
  have hG5_sub5 : G5 ⊆ F5 := Finset.insert_subset hg5_F5 hG4_sub5
  have hg0_not5 : g0 ∉ G5 := fun hm => (hF5_info g0 (hG5_sub5 hm)).2.1 rfl
  let S6 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := insert g0 G5
  have hsum_le1 := sigma_sum_le_one S6 (fun g => { u : E | p + ρm • u ∈ interior (rigidBody g) })
    (fun g _ => (isOpen_interior.preimage (continuous_const.add (continuous_const_smul ρm))).measurableSet)
    (by
      intro ga hga gb hgb hne; change Disjoint _ _
      rw [Set.disjoint_left]; intro u ⟨hua, _⟩ ⟨hub, _⟩
      have haP : ga ∈ P := (Finset.mem_insert.mp (Finset.mem_coe.mp hga)).elim (fun h => h ▸ hg0)
        (fun hm => (hF5_info ga (hG5_sub5 hm)).1)
      have hbP : gb ∈ P := (Finset.mem_insert.mp (Finset.mem_coe.mp hgb)).elim (fun h => h ▸ hg0)
        (fun hm => (hF5_info gb (hG5_sub5 hm)).1)
      exact Set.disjoint_left.mp (hP haP hbP hne) hua hub)
  rw [Finset.sum_insert hg0_not5, Finset.sum_insert hg5_not4] at hsum_le1
  have hg0_ge : alphaTet ≤ sigma { u : E | p + ρm • u ∈ interior (rigidBody g0) } := by
    rw [← hW0_open_sig]; refine sigma_mono_on_sphere fun u hu ⟨ha, hb⟩ => ?_
    have hyB : p + ρm • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρm_pos, hu, mul_one]; unfold s5Param; nlinarith
    rw [Set.mem_ofPred_eq, (hhost_w _ hyB).2, add_sub_cancel_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; exact ⟨mul_neg_of_pos_of_neg hρm_pos ha, mul_neg_of_pos_of_neg hρm_pos hb⟩
  have hbound_g : ∀ g ∈ G5, alphaTet - c1Tet * (if g ∈ G4 then s4Param else s5Param) ≤
      sigma { u : E | p + ρm • u ∈ interior (rigidBody g) } := by
    intro g hg
    rcases hF5_info g (hG5_sub5 hg) with ⟨hgP, hne, _⟩
    have hs_pos : 0 < (if g ∈ G4 then s4Param else s5Param) := by
      split_ifs <;> [unfold s4Param; unfold s5Param] <;> norm_num
    have hs_le1 : (if g ∈ G4 then s4Param else s5Param) < 1 := by
      split_ifs <;> [unfold s4Param; unfold s5Param] <;> norm_num
    have hle_m : ratio_of g ≤ ρm := le_trans (hmax g hg) (by dsimp only [ρm]; linarith)
    simp only [ratio_of, hg, ↓reduceDIte] at hle_m
    have hd_le : ‖q_of g hg - p‖ ≤ (if g ∈ G4 then s4Param else s5Param) * ρm := by
      have := (div_le_iff₀ hs_pos).mp hle_m; linarith
    exact sigma_clean_neighbor_ge hP hg0 hgP hne hclean hρm_pos hρm_lt hs_pos.le
      (hqR_of g hg) hd_le (by nlinarith)
  have hg5_ge : alphaTet - c1Tet * s5Param ≤ sigma { u : E | p + ρm • u ∈ interior (rigidBody g5) } := by
    have h1 := hbound_g g5 (Finset.mem_insert_self _ _); simpa [hg5_not4] using h1
  have hG4_ge : 4 * (alphaTet - c1Tet * s4Param) ≤ ∑ g ∈ G4, sigma { u : E | p + ρm • u ∈ interior (rigidBody g) } := by
    have h1 : (4 : ℝ) * (alphaTet - c1Tet * s4Param) = ∑ _g ∈ G4, (alphaTet - c1Tet * s4Param) := by
      rw [Finset.sum_const, hG4_card, nsmul_eq_mul]; norm_num
    rw [h1]; refine Finset.sum_le_sum fun g hg => ?_
    have h2 := hbound_g g (Finset.mem_insert_of_mem hg); simpa [hg] using h2
  have h6_gt1 : 1 < 6 * alphaTet - c1Tet * (4 * s4Param + s5Param) := by
    unfold s4Param s5Param; nlinarith [alphaTet_gt, c1Tet_lt]
  linarith

private lemma clean_level4_peel_d2 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 g4 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (hg4P : g4 ∈ P) (hg4_ne : g4 ≠ g0)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h14 : g1 ≠ g4) (h23 : g2 ≠ g3) (h24 : g2 ≠ g4) (h34 : g3 ≠ g4)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hhit2 : (rigidBody g2 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    (hhit3 : (rigidBody g3 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    (hhit4 : (rigidBody g4 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 n1_4 n2_4 q0_4 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hmin_2 : ∀ y : E, inner ℝ (y - q0_2) n1_2 = 0 → inner ℝ (y - q0_2) n2_2 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hmin_3 : ∀ y : E, inner ℝ (y - q0_3) n1_3 = 0 → inner ℝ (y - q0_3) n2_3 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hn1_4 : ‖n1_4‖ = 1) (hn2_4 : ‖n2_4‖ = 1) (hdot_4 : inner ℝ n1_4 n2_4 = -Real.cos thetaTet)
    (hmin_4 : ∀ y : E, inner ℝ (y - q0_4) n1_4 = 0 → inner ℝ (y - q0_4) n2_4 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_4 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g4 ↔ inner ℝ (y - q0_4) n1_4 ≤ 0 ∧ inner ℝ (y - q0_4) n2_4 ≤ 0) ∧
      (y ∈ interior (rigidBody g4) ↔ inner ℝ (y - q0_4) n1_4 < 0 ∧ inner ℝ (y - q0_4) n2_4 < 0))
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho4Param)
    (hd23 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖)
    (hd34 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖) :
    ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e24Param * rho4Param := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hW0_open_sig : sigma { u : E | inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 } = alphaTet :=
    sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  by_contra hge; push Not at hge
  set ρp : ℝ := (e24Param / invSinTet) * rho4Param
  have hρp0 : 0 < ρp := by have := e24Param_gt; have := invSinTet_gt; dsimp only [ρp]; positivity
  have hρp_lt : ρp < rLocParam := by
    dsimp only [ρp]; unfold rho4Param
    have : e24Param / invSinTet * s4Param < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith [invSinTet_gt])]; unfold s4Param; linarith [e24Param_lt, invSinTet_gt]
    nlinarith
  have hrho4_lt : rho4Param < ρp := by
    dsimp only [ρp]; have : 1 < e24Param / invSinTet := (one_lt_div (by linarith [invSinTet_gt])).mpr (by linarith [e24Param_gt, invSinTet_lt])
    nlinarith
  have hinv_eq : invSinTet * ρp = e24Param * rho4Param := by
    dsimp only [ρp]
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    field_simp [his]
  have hpeel5_sum : sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g2) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g3) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g4) } ≤ 1 := by
    let S5 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := {g0, g1, g2, g3, g4}
    have hsum := sigma_sum_le_one S5 (fun g => { u : E | p + ρp • u ∈ interior (rigidBody g) })
      (fun g _ => (isOpen_interior.preimage (continuous_const.add (continuous_const_smul ρp))).measurableSet)
      (by
        intro ga hga gb hgb hne; change Disjoint _ _
        rw [Set.disjoint_left]; intro u ⟨hua, _⟩ ⟨hub, _⟩
        have haP : ga ∈ P := by
          have hm := Finset.mem_coe.mp hga; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hbP : gb ∈ P := by
          have hm := Finset.mem_coe.mp hgb; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        exact Set.disjoint_left.mp (hP haP hbP hne) hua hub)
    simp only [S5, Finset.sum_insert (show g0 ∉ ({g1, g2, g3, g4} : Finset _) by simp [hg1_ne.symm, hg2_ne.symm, hg3_ne.symm, hg4_ne.symm]),
      Finset.sum_insert (show g1 ∉ ({g2, g3, g4} : Finset _) by simp [h12, h13, h14]),
      Finset.sum_insert (show g2 ∉ ({g3, g4} : Finset _) by simp [h23, h24]), Finset.sum_pair h34] at hsum
    linarith only [hsum]
  have hhost_ge : alphaTet ≤ sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } := by
    rw [← hW0_open_sig]; refine sigma_mono_on_sphere fun u hu ⟨ha, hb⟩ => ?_
    have hyB : p + ρp • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρp0, hu, mul_one]; unfold s5Param; nlinarith
    rw [Set.mem_ofPred_eq, (hhost_w _ hyB).2, add_sub_cancel_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; exact ⟨mul_neg_of_pos_of_neg hρp0 ha, mul_neg_of_pos_of_neg hρp0 hb⟩
  have hg1_st : alphaTet - c1Tet * (invSinTet * rho4Param / ρp) <
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } := by
    have h1' := sigma_neighbor_edgept_ge (p := p) (e := ‖p - q0_1‖) hn1_1 hn2_1 hdot_1 hρp0
      (norm_nonneg _) (by rw [norm_sub_rev]) fun u hu h12' =>
      (hcls_1 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
    have hc1_pos : 0 < c1Tet := by linarith [c1Tet_gt]
    have := div_lt_div_of_pos_right hd1_lt hρp0; nlinarith only [h1', hc1_pos, this]
  have hg2_ge := sigma_pure_cap_ge_of_hit hP hg0 hg2P hg2_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit2 hn1_2 hn2_2 hdot_2 hmin_2 hcls_2 (by linarith only [hge, hinv_eq])
  have hg3_ge := sigma_pure_cap_ge_of_hit hP hg0 hg3P hg3_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit3 hn1_3 hn2_3 hdot_3 hmin_3 hcls_3 (by linarith only [hge, hd23, hinv_eq])
  have hg4_ge := sigma_pure_cap_ge_of_hit hP hg0 hg4P hg4_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit4 hn1_4 hn2_4 hdot_4 hmin_4 hcls_4 (by linarith only [hge, hd23, hd34, hinv_eq])
  have hexact : 2 * alphaTet - c1Tet * (invSinTet * rho4Param / ρp) + 3 * ((1 - rho4Param / ρp) / 2) = 1 := by
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    have hden : 2 * (2 * alphaTet + 1 / 2) ≠ 0 := by linarith [alphaTet_gt]
    have hnum : 3 + 2 * c1Tet * invSinTet ≠ 0 := by have := c1Tet_gt; have := invSinTet_gt; positivity
    have hrat : rho4Param / ρp = (2 * (2 * alphaTet + 1 / 2)) / (3 + 2 * c1Tet * invSinTet) :=
      peel_ratio_id hnum hden his hrho4_pos.ne' (by dsimp only [ρp]; unfold e24Param; rfl)
    rw [mul_div_assoc invSinTet, hrat]; field_simp [hnum]; ring
  linarith only [hpeel5_sum, hhost_ge, hg1_st, hg2_ge, hg3_ge, hg4_ge, hexact]

private lemma clean_level4_peel_d3 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 g4 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (hg4P : g4 ∈ P) (hg4_ne : g4 ≠ g0)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h14 : g1 ≠ g4) (h23 : g2 ≠ g3) (h24 : g2 ≠ g4) (h34 : g3 ≠ g4)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hhit3 : (rigidBody g3 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    (hhit4 : (rigidBody g4 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 n1_4 n2_4 q0_4 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hmin_3 : ∀ y : E, inner ℝ (y - q0_3) n1_3 = 0 → inner ℝ (y - q0_3) n2_3 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hn1_4 : ‖n1_4‖ = 1) (hn2_4 : ‖n2_4‖ = 1) (hdot_4 : inner ℝ n1_4 n2_4 = -Real.cos thetaTet)
    (hmin_4 : ∀ y : E, inner ℝ (y - q0_4) n1_4 = 0 → inner ℝ (y - q0_4) n2_4 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_4 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g4 ↔ inner ℝ (y - q0_4) n1_4 ≤ 0 ∧ inner ℝ (y - q0_4) n2_4 ≤ 0) ∧
      (y ∈ interior (rigidBody g4) ↔ inner ℝ (y - q0_4) n1_4 < 0 ∧ inner ℝ (y - q0_4) n2_4 < 0))
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho4Param)
    (hd2_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e24Param * rho4Param)
    (hd34 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖) :
    ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ < e34Param * rho4Param := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hW0_open_sig : sigma { u : E | inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 } = alphaTet :=
    sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  by_contra hge; push Not at hge
  set ρp : ℝ := (e34Param / invSinTet) * rho4Param
  have hρp0 : 0 < ρp := by have := e34Param_gt; have := invSinTet_gt; dsimp only [ρp]; positivity
  have hρp_lt : ρp < rLocParam := by
    dsimp only [ρp]; unfold rho4Param
    have : e34Param / invSinTet * s4Param < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith [invSinTet_gt])]; unfold s4Param; linarith [e34Param_lt, invSinTet_gt]
    nlinarith
  have hrho4_lt : rho4Param < ρp := by
    dsimp only [ρp]; have : 1 < e34Param / invSinTet := (one_lt_div (by linarith [invSinTet_gt])).mpr (by linarith [e34Param_gt, invSinTet_lt])
    nlinarith
  have hinv_eq : invSinTet * ρp = e34Param * rho4Param := by
    dsimp only [ρp]
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    field_simp [his]
  have hpeel5_sum : sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g2) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g3) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g4) } ≤ 1 := by
    let S5 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := {g0, g1, g2, g3, g4}
    have hsum := sigma_sum_le_one S5 (fun g => { u : E | p + ρp • u ∈ interior (rigidBody g) })
      (fun g _ => (isOpen_interior.preimage (continuous_const.add (continuous_const_smul ρp))).measurableSet)
      (by
        intro ga hga gb hgb hne; change Disjoint _ _
        rw [Set.disjoint_left]; intro u ⟨hua, _⟩ ⟨hub, _⟩
        have haP : ga ∈ P := by
          have hm := Finset.mem_coe.mp hga; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hbP : gb ∈ P := by
          have hm := Finset.mem_coe.mp hgb; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        exact Set.disjoint_left.mp (hP haP hbP hne) hua hub)
    simp only [S5, Finset.sum_insert (show g0 ∉ ({g1, g2, g3, g4} : Finset _) by simp [hg1_ne.symm, hg2_ne.symm, hg3_ne.symm, hg4_ne.symm]),
      Finset.sum_insert (show g1 ∉ ({g2, g3, g4} : Finset _) by simp [h12, h13, h14]),
      Finset.sum_insert (show g2 ∉ ({g3, g4} : Finset _) by simp [h23, h24]), Finset.sum_pair h34] at hsum
    linarith only [hsum]
  have hhost_ge : alphaTet ≤ sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } := by
    rw [← hW0_open_sig]; refine sigma_mono_on_sphere fun u hu ⟨ha, hb⟩ => ?_
    have hyB : p + ρp • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρp0, hu, mul_one]; unfold s5Param; nlinarith
    rw [Set.mem_ofPred_eq, (hhost_w _ hyB).2, add_sub_cancel_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; exact ⟨mul_neg_of_pos_of_neg hρp0 ha, mul_neg_of_pos_of_neg hρp0 hb⟩
  have hg1_st : alphaTet - c1Tet * (invSinTet * rho4Param / ρp) <
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } := by
    have h1' := sigma_neighbor_edgept_ge (p := p) (e := ‖p - q0_1‖) hn1_1 hn2_1 hdot_1 hρp0
      (norm_nonneg _) (by rw [norm_sub_rev]) fun u hu h12' =>
      (hcls_1 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
    have hc1_pos : 0 < c1Tet := by linarith [c1Tet_gt]
    have := div_lt_div_of_pos_right hd1_lt hρp0; nlinarith only [h1', hc1_pos, this]
  have hg2_ge := sigma_neighbor_edgept_ge (p := p) (e := e24Param * rho4Param) hn1_2 hn2_2 hdot_2 hρp0
    (by have := e24Param_gt; positivity) (by rw [norm_sub_rev]; exact hd2_lt.le) fun u hu h12' =>
      (hcls_2 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
  have hg3_ge := sigma_pure_cap_ge_of_hit hP hg0 hg3P hg3_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit3 hn1_3 hn2_3 hdot_3 hmin_3 hcls_3 (by linarith only [hge, hinv_eq])
  have hg4_ge := sigma_pure_cap_ge_of_hit hP hg0 hg4P hg4_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit4 hn1_4 hn2_4 hdot_4 hmin_4 hcls_4 (by linarith only [hge, hd34, hinv_eq])
  have hexact : 3 * alphaTet - c1Tet * (invSinTet * rho4Param / ρp) - c1Tet * (e24Param * rho4Param / ρp) +
      (1 - rho4Param / ρp) = 1 := by
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    have hden : 6 * alphaTet ≠ 0 := by linarith [alphaTet_gt]
    set D : ℝ := 2 + 2 * c1Tet * (invSinTet + e24Param) with hD_def
    have hD : D ≠ 0 := by rw [hD_def]; have := c1Tet_gt; have := invSinTet_gt; have := e24Param_gt; positivity
    have hrat : rho4Param / ρp = (6 * alphaTet) / D :=
      peel_ratio_id hD hden his hrho4_pos.ne' (by dsimp only [ρp]; unfold e34Param; rw [← hD_def])
    rw [mul_div_assoc invSinTet, mul_div_assoc e24Param, hrat]; field_simp [hD]; rw [hD_def]; ring
  linarith only [hpeel5_sum, hhost_ge, hg1_st, hg2_ge, hg3_ge, hg4_ge, hexact]

private lemma clean_level4_peel_d4 {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 g4 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (hg4P : g4 ∈ P) (hg4_ne : g4 ≠ g0)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h14 : g1 ≠ g4) (h23 : g2 ≠ g3) (h24 : g2 ≠ g4) (h34 : g3 ≠ g4)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    (hhit4 : (rigidBody g4 ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho4Param).Nonempty)
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 n1_4 n2_4 q0_4 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hn1_4 : ‖n1_4‖ = 1) (hn2_4 : ‖n2_4‖ = 1) (hdot_4 : inner ℝ n1_4 n2_4 = -Real.cos thetaTet)
    (hmin_4 : ∀ y : E, inner ℝ (y - q0_4) n1_4 = 0 → inner ℝ (y - q0_4) n2_4 = 0 →
      ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - y‖)
    (hcls_4 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g4 ↔ inner ℝ (y - q0_4) n1_4 ≤ 0 ∧ inner ℝ (y - q0_4) n2_4 ≤ 0) ∧
      (y ∈ interior (rigidBody g4) ↔ inner ℝ (y - q0_4) n1_4 < 0 ∧ inner ℝ (y - q0_4) n2_4 < 0))
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho4Param)
    (hd2_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e24Param * rho4Param)
    (hd3_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ < e34Param * rho4Param) :
    ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖ < e44Param * rho4Param := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hW0_open_sig : sigma { u : E | inner ℝ u n0_1 < 0 ∧ inner ℝ u n0_2 < 0 } = alphaTet :=
    sigma_centered_open_wedge_eq thetaTet_pos thetaTet_lt_pi hn0_1 hn0_2 hdot0
  by_contra hge; push Not at hge
  set ρp : ℝ := (e44Param / invSinTet) * rho4Param
  have hρp0 : 0 < ρp := by have := e44Param_gt; have := invSinTet_gt; dsimp only [ρp]; positivity
  have hρp_lt : ρp < rLocParam := by
    dsimp only [ρp]; unfold rho4Param
    have : e44Param / invSinTet * s4Param < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith [invSinTet_gt])]; unfold s4Param; linarith [e44Param_lt, invSinTet_gt]
    nlinarith
  have hrho4_lt : rho4Param < ρp := by
    dsimp only [ρp]; have : 1 < e44Param / invSinTet := (one_lt_div (by linarith [invSinTet_gt])).mpr (by linarith [e44Param_gt, invSinTet_lt])
    nlinarith
  have hinv_eq : invSinTet * ρp = e44Param * rho4Param := by
    dsimp only [ρp]
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    field_simp [his]
  have hpeel5_sum : sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g2) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g3) } +
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g4) } ≤ 1 := by
    let S5 : Finset (E × (E ≃ₗᵢ[ℝ] E)) := {g0, g1, g2, g3, g4}
    have hsum := sigma_sum_le_one S5 (fun g => { u : E | p + ρp • u ∈ interior (rigidBody g) })
      (fun g _ => (isOpen_interior.preimage (continuous_const.add (continuous_const_smul ρp))).measurableSet)
      (by
        intro ga hga gb hgb hne; change Disjoint _ _
        rw [Set.disjoint_left]; intro u ⟨hua, _⟩ ⟨hub, _⟩
        have haP : ga ∈ P := by
          have hm := Finset.mem_coe.mp hga; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hbP : gb ∈ P := by
          have hm := Finset.mem_coe.mp hgb; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
        exact Set.disjoint_left.mp (hP haP hbP hne) hua hub)
    simp only [S5, Finset.sum_insert (show g0 ∉ ({g1, g2, g3, g4} : Finset _) by simp [hg1_ne.symm, hg2_ne.symm, hg3_ne.symm, hg4_ne.symm]),
      Finset.sum_insert (show g1 ∉ ({g2, g3, g4} : Finset _) by simp [h12, h13, h14]),
      Finset.sum_insert (show g2 ∉ ({g3, g4} : Finset _) by simp [h23, h24]), Finset.sum_pair h34] at hsum
    linarith only [hsum]
  have hhost_ge : alphaTet ≤ sigma { u : E | p + ρp • u ∈ interior (rigidBody g0) } := by
    rw [← hW0_open_sig]; refine sigma_mono_on_sphere fun u hu ⟨ha, hb⟩ => ?_
    have hyB : p + ρp • u ∈ Metric.ball p ((1 + s5Param) * rLocParam) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρp0, hu, mul_one]; unfold s5Param; nlinarith
    rw [Set.mem_ofPred_eq, (hhost_w _ hyB).2, add_sub_cancel_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; exact ⟨mul_neg_of_pos_of_neg hρp0 ha, mul_neg_of_pos_of_neg hρp0 hb⟩
  have hg1_st : alphaTet - c1Tet * (invSinTet * rho4Param / ρp) <
      sigma { u : E | p + ρp • u ∈ interior (rigidBody g1) } := by
    have h1' := sigma_neighbor_edgept_ge (p := p) (e := ‖p - q0_1‖) hn1_1 hn2_1 hdot_1 hρp0
      (norm_nonneg _) (by rw [norm_sub_rev]) fun u hu h12' =>
      (hcls_1 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
    have hc1_pos : 0 < c1Tet := by linarith [c1Tet_gt]
    have := div_lt_div_of_pos_right hd1_lt hρp0; nlinarith only [h1', hc1_pos, this]
  have hg2_ge := sigma_neighbor_edgept_ge (p := p) (e := e24Param * rho4Param) hn1_2 hn2_2 hdot_2 hρp0
    (by have := e24Param_gt; positivity) (by rw [norm_sub_rev]; exact hd2_lt.le) fun u hu h12' =>
      (hcls_2 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
  have hg3_ge := sigma_neighbor_edgept_ge (p := p) (e := e34Param * rho4Param) hn1_3 hn2_3 hdot_3 hρp0
    (by have := e34Param_gt; positivity) (by rw [norm_sub_rev]; exact hd3_lt.le) fun u hu h12' =>
      (hcls_3 _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρp0, hu, mul_one]; exact hρp_lt)).2.mpr h12'
  have hg4_ge := sigma_pure_cap_ge_of_hit hP hg0 hg4P hg4_ne hclean hρp0 hρp_lt
    hrho4_pos.le hrho4_lt hhit4 hn1_4 hn2_4 hdot_4 hmin_4 hcls_4 (by linarith only [hge, hinv_eq])
  have hexact : 4 * alphaTet - c1Tet * (invSinTet * rho4Param / ρp) - c1Tet * (e24Param * rho4Param / ρp) -
      c1Tet * (e34Param * rho4Param / ρp) + (1 - rho4Param / ρp) / 2 = 1 := by
    have his : invSinTet ≠ 0 := by linarith [invSinTet_gt]
    have hden : 2 * (4 * alphaTet - 1 / 2) ≠ 0 := by linarith [alphaTet_gt]
    set D : ℝ := 1 + 2 * c1Tet * (invSinTet + e24Param + e34Param) with hD_def
    have hD : D ≠ 0 := by
      rw [hD_def]; have := c1Tet_gt; have := invSinTet_gt; have := e24Param_gt; have := e34Param_gt; positivity
    have hrat : rho4Param / ρp = (2 * (4 * alphaTet - 1 / 2)) / D :=
      peel_ratio_id hD hden his hrho4_pos.ne' (by dsimp only [ρp]; unfold e44Param; rw [← hD_def])
    rw [mul_div_assoc invSinTet, mul_div_assoc e24Param, mul_div_assoc e34Param, hrat]
    field_simp [hD]; rw [hD_def]; ring
  linarith only [hpeel5_sum, hhost_ge, hg1_st, hg2_ge, hg3_ge, hg4_ge, hexact]

private lemma clean_level4_gLim5_ub {u : ℝ} (hu1 : r05Param < u) :
    e44Param * rho4Param / (u * rho5Param) ≤ gLim5Param := by
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho5_pos : 0 < rho5Param := by unfold rho5Param s5Param rLocParam; norm_num
  have h1' : e44Param * rho4Param / (u * rho5Param) ≤ e44Param * rho4Param / (r05Param * rho5Param) :=
    div_le_div_of_nonneg_left (by have := e44Param_gt; positivity) (mul_pos r05Param_pos hrho5_pos)
      (mul_le_mul_of_nonneg_right hu1.le hrho5_pos.le)
  have h2' : e44Param * rho4Param / (r05Param * rho5Param) =
      e44Param / (invSinTet + e24Param + e34Param + e44Param) * ((1 - 5 * alphaTet) / cUp5Rat) := by
    unfold r05Param rho4Param rho5Param
    have h15 : 1 - 5 * alphaTet ≠ 0 := by linarith [alphaTet_lt]
    have hc5 : cUp5Rat ≠ 0 := by unfold cUp5Rat; norm_num
    have hs4 : s4Param ≠ 0 := by unfold s4Param; norm_num
    have hs5 : s5Param ≠ 0 := by unfold s5Param; norm_num
    have hS4 : invSinTet + e24Param + e34Param + e44Param ≠ 0 := by
      linarith [invSinTet_gt, e24Param_gt, e34Param_gt, e44Param_gt]
    field_simp [h15, hc5, hs4, hs5, hr_pos.ne', hS4]
  have h3' : e44Param / (invSinTet + e24Param + e34Param + e44Param) * ((1 - 5 * alphaTet) / cUp5Rat) ≤ gLim5Param := by
    have hS4 : 0 < invSinTet + e24Param + e34Param + e44Param := by
      linarith [invSinTet_gt, e24Param_gt, e34Param_gt, e44Param_gt]
    have hc5 : 0 < cUp5Rat := by unfold cUp5Rat; norm_num
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hS4 hc5)]
    unfold cUp5Rat gLim5Param
    have hnum : e44Param * (1 - 5 * alphaTet) < (9089 / 1000) * (1 - 5 * (1959130 / 10000000)) := by
      nlinarith only [e44Param_gt, e44Param_lt, alphaTet_gt, alphaTet_lt]
    have hden : (1060660 / 1000000 + 2147 / 1000 + 3475 / 1000 + 9082 / 1000) * (252 / 1000) <
        (invSinTet + e24Param + e34Param + e44Param) * (252 / 1000) := by
      linarith only [invSinTet_gt, e24Param_gt, e34Param_gt, e44Param_gt]
    linarith only [hnum, hden]
  linarith only [h1', h2', h3']

private lemma clean_level4_ball5 [DecidableEq (E × (E ≃ₗᵢ[ℝ] E))]
    {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 g1 g2 g3 g4 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P)
    (hg1P : g1 ∈ P) (hg1_ne : g1 ≠ g0) (hg2P : g2 ∈ P) (hg2_ne : g2 ≠ g0)
    (hg3P : g3 ∈ P) (hg3_ne : g3 ≠ g0) (hg4P : g4 ∈ P) (hg4_ne : g4 ≠ g0)
    (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h14 : g1 ≠ g4) (h23 : g2 ≠ g3) (h24 : g2 ≠ g4) (h34 : g3 ≠ g4)
    {k : Fin 6} {t : ℝ} (hclean : isCleanEdgePt P g0 k t)
    (F_all F5 : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all)
    (hF5_eq : F5 = {g1, g2, g3, g4})
    (hF5_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param, x ∈ rigidBody h → h ∈ F5)
    {n0_1 n0_2 : E} (hn0_1 : ‖n0_1‖ = 1) (hn0_2 : ‖n0_2‖ = 1)
    (hdot0 : inner ℝ n0_1 n0_2 = -Real.cos thetaTet)
    (hhost_w : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) ((1 + s5Param) * rLocParam),
      (y ∈ rigidBody g0 ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 ≤ 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g0) ↔ inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_1 < 0 ∧
        inner ℝ (y - (g0.1 + g0.2 (tetEdgePt k t))) n0_2 < 0))
    {n1_1 n2_1 q0_1 n1_2 n2_2 q0_2 n1_3 n2_3 q0_3 n1_4 n2_4 q0_4 : E}
    (hn1_1 : ‖n1_1‖ = 1) (hn2_1 : ‖n2_1‖ = 1) (hdot_1 : inner ℝ n1_1 n2_1 = -Real.cos thetaTet)
    (hcls_1 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g1 ↔ inner ℝ (y - q0_1) n1_1 ≤ 0 ∧ inner ℝ (y - q0_1) n2_1 ≤ 0) ∧
      (y ∈ interior (rigidBody g1) ↔ inner ℝ (y - q0_1) n1_1 < 0 ∧ inner ℝ (y - q0_1) n2_1 < 0))
    (hn1_2 : ‖n1_2‖ = 1) (hn2_2 : ‖n2_2‖ = 1) (hdot_2 : inner ℝ n1_2 n2_2 = -Real.cos thetaTet)
    (hcls_2 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g2 ↔ inner ℝ (y - q0_2) n1_2 ≤ 0 ∧ inner ℝ (y - q0_2) n2_2 ≤ 0) ∧
      (y ∈ interior (rigidBody g2) ↔ inner ℝ (y - q0_2) n1_2 < 0 ∧ inner ℝ (y - q0_2) n2_2 < 0))
    (hn1_3 : ‖n1_3‖ = 1) (hn2_3 : ‖n2_3‖ = 1) (hdot_3 : inner ℝ n1_3 n2_3 = -Real.cos thetaTet)
    (hcls_3 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g3 ↔ inner ℝ (y - q0_3) n1_3 ≤ 0 ∧ inner ℝ (y - q0_3) n2_3 ≤ 0) ∧
      (y ∈ interior (rigidBody g3) ↔ inner ℝ (y - q0_3) n1_3 < 0 ∧ inner ℝ (y - q0_3) n2_3 < 0))
    (hn1_4 : ‖n1_4‖ = 1) (hn2_4 : ‖n2_4‖ = 1) (hdot_4 : inner ℝ n1_4 n2_4 = -Real.cos thetaTet)
    (hcls_4 : ∀ y ∈ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rLocParam,
      (y ∈ rigidBody g4 ↔ inner ℝ (y - q0_4) n1_4 ≤ 0 ∧ inner ℝ (y - q0_4) n2_4 ≤ 0) ∧
      (y ∈ interior (rigidBody g4) ↔ inner ℝ (y - q0_4) n1_4 < 0 ∧ inner ℝ (y - q0_4) n2_4 < 0))
    (hd12 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖)
    (hd23 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖)
    (hd34 : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ ≤ ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖)
    (hd1_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_1‖ < invSinTet * rho4Param)
    (hd2_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_2‖ < e24Param * rho4Param)
    (hd3_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_3‖ < e34Param * rho4Param)
    (hd4_lt : ‖(g0.1 + g0.2 (tetEdgePt k t)) - q0_4‖ < e44Param * rho4Param) :
    ENNReal.ofReal (dS5Rat * (π ^ 2 * rho5Param ^ 2)) ≤
      ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho5Param x := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_void : Set E := (⋃ h ∈ P, rigidBody h)ᶜ
  set E_fin : Set E := (⋃ h ∈ F_all, rigidBody h)ᶜ
  have hr_pos : 0 < rLocParam := by unfold rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho5_pos : 0 < rho5Param := by unfold rho5Param s5Param rLocParam; norm_num
  have hrho5_lt_r : rho5Param < rLocParam := by unfold rho5Param s5Param rLocParam; norm_num
  have hpi5_pos : 0 < π ^ 2 * rho5Param ^ 2 := by positivity
  have hmRB : ∀ h : E × (E ≃ₗᵢ[ℝ] E), MeasurableSet (rigidBody h) := fun h => by
    have hpre : rigidBody h = (fun y => h.2.symm (y - h.1)) ⁻¹' Ktet := by ext y; exact rigidBody_mem_iff h y
    rw [hpre]; exact Ktet_measurable.preimage (h.2.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hmEfin : MeasurableSet E_fin :=
    (MeasurableSet.biUnion (Finset.countable_toSet F_all) (fun h _ => hmRB h)).compl
  have hEfin_ball_sub : E_fin ∩ Metric.ball p rho5Param ⊆ E_void := by
    intro x ⟨hxE, hxB⟩ hxU
    rcases Set.mem_iUnion₂.mp hxU with ⟨h, hhP, hxh⟩
    exact hxE (Set.mem_iUnion₂.mpr ⟨h, hF_all_cov h hhP ⟨x, hxh, hxB⟩, hxh⟩)
  have hsh : ∀ u ∈ Set.Ioo r05Param 1,
      (1 - 5 * alphaTet) * (1 - r05Param / u) ≤
        sigma { v : E | p + (u * rho5Param) • v ∈ E_fin ∩ Metric.ball p rho5Param } := by
    intro u hu
    have hu0 : 0 < u := lt_trans r05Param_pos hu.1
    have huρ_pos : 0 < u * rho5Param := mul_pos hu0 hrho5_pos
    have huρ_lt : u * rho5Param < rLocParam := by
      have h1' : u * rho5Param < rho5Param := by nlinarith [hu.2]
      linarith [hrho5_lt_r]
    have hge_ub : e44Param * rho4Param / (u * rho5Param) ≤ gLim5Param := clean_level4_gLim5_ub hu.1
    have hg5_lt : gLim5Param < 2 * √2 / 3 := by unfold gLim5Param; linarith only [sqrt_two_gt]
    have hg1_ub := clean_wedge_ub_of_e hP hg0 hg1P hg1_ne hclean hn1_1 hn2_1 hdot_1 hcls_1 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right (by linarith only [hd12, hd23, hd34, hd4_lt]) huρ_pos.le) hge_ub)
      hg5_lt cUpTet_gLim5_le
    have hg2_ub := clean_wedge_ub_of_e hP hg0 hg2P hg2_ne hclean hn1_2 hn2_2 hdot_2 hcls_2 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right (by linarith only [hd23, hd34, hd4_lt]) huρ_pos.le) hge_ub)
      hg5_lt cUpTet_gLim5_le
    have hg3_ub := clean_wedge_ub_of_e hP hg0 hg3P hg3_ne hclean hn1_3 hn2_3 hdot_3 hcls_3 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right (by linarith only [hd34, hd4_lt]) huρ_pos.le) hge_ub)
      hg5_lt cUpTet_gLim5_le
    have hg4_ub := clean_wedge_ub_of_e hP hg0 hg4P hg4_ne hclean hn1_4 hn2_4 hdot_4 hcls_4 huρ_pos huρ_lt
      (le_trans (div_le_div_of_nonneg_right hd4_lt.le huρ_pos.le) hge_ub)
      hg5_lt cUpTet_gLim5_le
    have hsum_F5 : ∑ h ∈ F5, sigma { v : E | p + (u * rho5Param) • v ∈ rigidBody h } ≤
        4 * alphaTet + cUp5Rat * ((invSinTet + e24Param + e34Param + e44Param) * rho4Param / (u * rho5Param)) := by
      rw [hF5_eq, Finset.sum_insert (show g1 ∉ ({g2, g3, g4} : Finset _) by simp [h12, h13, h14]),
        Finset.sum_insert (show g2 ∉ ({g3, g4} : Finset _) by simp [h23, h24]), Finset.sum_pair h34]
      have hc5_nn : 0 ≤ cUp5Rat := by unfold cUp5Rat; norm_num
      have hadd_e : ‖p - q0_1‖ / (u * rho5Param) + ‖p - q0_2‖ / (u * rho5Param) +
          ‖p - q0_3‖ / (u * rho5Param) + ‖p - q0_4‖ / (u * rho5Param) ≤
          (invSinTet + e24Param + e34Param + e44Param) * rho4Param / (u * rho5Param) := by
        rw [← add_div, ← add_div, ← add_div]
        have hdist : (invSinTet + e24Param + e34Param + e44Param) * rho4Param =
            invSinTet * rho4Param + e24Param * rho4Param + e34Param * rho4Param + e44Param * rho4Param := by ring
        exact div_le_div_of_nonneg_right (by linarith only [hd1_lt, hd2_lt, hd3_lt, hd4_lt, hdist]) huρ_pos.le
      have hmul := mul_le_mul_of_nonneg_left hadd_e hc5_nn
      have hdist_c : cUp5Rat * (‖p - q0_1‖ / (u * rho5Param) + ‖p - q0_2‖ / (u * rho5Param) +
          ‖p - q0_3‖ / (u * rho5Param) + ‖p - q0_4‖ / (u * rho5Param)) =
          cUp5Rat * (‖p - q0_1‖ / (u * rho5Param)) + cUp5Rat * (‖p - q0_2‖ / (u * rho5Param)) +
          cUp5Rat * (‖p - q0_3‖ / (u * rho5Param)) + cUp5Rat * (‖p - q0_4‖ / (u * rho5Param)) := by ring
      linarith only [hg1_ub, hg2_ub, hg3_ub, hg4_ub, hmul, hdist_c]
    have hvoid_u := clean_shell_void_ge F_all hF_all_P hn0_1 hn0_2 hdot0 hhost_w
      hrho5_pos le_rfl F5 hF5_hit ⟨hu0, hu.2⟩
    have hrew : cUp5Rat * ((invSinTet + e24Param + e34Param + e44Param) * rho4Param / (u * rho5Param)) =
        (1 - 5 * alphaTet) * (r05Param / u) := by
      unfold r05Param rho4Param rho5Param
      have h15 : 1 - 5 * alphaTet ≠ 0 := by linarith [alphaTet_lt]
      have hs5 : s5Param ≠ 0 := by unfold s5Param; norm_num
      field_simp [h15, hs5, hr_pos.ne', hu0.ne']
    have hdist_r : (1 - 5 * alphaTet) * (1 - r05Param / u) =
        (1 - 5 * alphaTet) - (1 - 5 * alphaTet) * (r05Param / u) := by ring
    linarith only [hvoid_u, hsum_F5, hrew, hdist_r]
  have hdcc := dcc_ge_of_shell_lb hrho5_pos r05Param_pos.le (by linarith [r05Param_lt])
    (by linarith [alphaTet_lt]) (hmEfin.inter Metric.isOpen_ball.measurableSet) hsh
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right dS5Rat_le_m4e hpi5_pos.le))
    (le_trans hdcc (lintegral_mono_set hEfin_ball_sub))

private lemma finset_card_eq_three_sorted {α : Type*} [DecidableEq α]
    {F : Finset α} (hcard : F.card = 3) (f : α → ℝ) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {a, b, c} ∧ f a ≤ f b ∧ f b ≤ f c := by
  rcases Finset.exists_min_image F f (Finset.card_pos.mp (by omega)) with ⟨a, ha, hma⟩
  let R1 := F.erase a
  have hR1c : R1.card = 2 := by rw [Finset.card_erase_of_mem ha]; omega
  rcases Finset.exists_min_image R1 f (Finset.card_pos.mp (by omega)) with ⟨b, hbR, hmb⟩
  rcases Finset.mem_erase.mp hbR with ⟨hba, hb⟩
  let R2 := R1.erase b
  have hR2c : R2.card = 1 := by rw [Finset.card_erase_of_mem hbR]; omega
  rcases Finset.card_eq_one.mp hR2c with ⟨c, hR2_eq⟩
  have hcR2 : c ∈ R2 := hR2_eq ▸ Finset.mem_singleton_self c
  rcases Finset.mem_erase.mp hcR2 with ⟨hcb, hcR1⟩
  rcases Finset.mem_erase.mp hcR1 with ⟨hca, hc⟩
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_, hma b hb, hmb c hcR1⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases x1 : x = a
    · exact Or.inl x1
    · by_cases x2 : x = b
      · exact Or.inr (Or.inl x2)
      · have hxR2 : x ∈ R2 := Finset.mem_erase.mpr ⟨x2, Finset.mem_erase.mpr ⟨x1, hx⟩⟩
        rw [hR2_eq] at hxR2; exact Or.inr (Or.inr (Finset.mem_singleton.mp hxR2))
  · rw [hcard, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hba.symm, hca.symm⟩),
      Finset.card_pair hcb.symm]

private lemma finset_card_eq_four_sorted {α : Type*} [DecidableEq α]
    {F : Finset α} (hcard : F.card = 4) (f : α → ℝ) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F = {a, b, c, d} ∧ f a ≤ f b ∧ f b ≤ f c ∧ f c ≤ f d := by
  rcases Finset.exists_min_image F f (Finset.card_pos.mp (by omega)) with ⟨a, ha, hma⟩
  let R1 := F.erase a
  have hR1c : R1.card = 3 := by rw [Finset.card_erase_of_mem ha]; omega
  rcases finset_card_eq_three_sorted hR1c f with ⟨b, c, d, hbc, hbd, hcd, hR1_eq, hfb, hfc⟩
  have hbR1 : b ∈ R1 := hR1_eq ▸ by simp
  have hcR1 : c ∈ R1 := hR1_eq ▸ by simp
  have hdR1 : d ∈ R1 := hR1_eq ▸ by simp
  rcases Finset.mem_erase.mp hbR1 with ⟨hba, hb⟩
  rcases Finset.mem_erase.mp hcR1 with ⟨hca, _⟩
  rcases Finset.mem_erase.mp hdR1 with ⟨hda, _⟩
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_, hma b hb, hfb, hfc⟩
  rw [← Finset.insert_erase ha]; exact congrArg (insert a) hR1_eq

theorem clean_four_ball_closure {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {g0 : E × (E ≃ₗᵢ[ℝ] E)} (hg0 : g0 ∈ P) {k : Fin 6} {t : ℝ}
    (hclean : isCleanEdgePt P g0 k t)
    (F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hF_all_cov : ∀ h ∈ P, (rigidBody h ∩ Metric.ball (g0.1 + g0.2 (tetEdgePt k t)) rho5Param).Nonempty → h ∈ F_all) :
    ENNReal.ofReal 1 ≤
      ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2)) *
        (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho0Param x) +
      ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2)) *
        (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho1Param x) +
      ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2)) *
        (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho4Param x) +
      ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2)) *
        (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight (g0.1 + g0.2 (tetEdgePt k t)) rho5Param x) := by
  classical
  set p : E := g0.1 + g0.2 (tetEdgePt k t)
  set E_void : Set E := (⋃ h ∈ P, rigidBody h)ᶜ
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho5_pos : 0 < rho5Param := by unfold rho5Param s5Param rLocParam; norm_num
  have hrho0_le1 : rho0Param ≤ rho1Param := by unfold rho0Param rho1Param s0Param s1Param rLocParam; norm_num
  have hrho1_le4 : rho1Param ≤ rho4Param := by unfold rho1Param rho4Param s1Param s4Param rLocParam; norm_num
  have hrho4_le5 : rho4Param ≤ rho5Param := by unfold rho4Param rho5Param s4Param s5Param rLocParam; norm_num
  have hrho5_lt_r : rho5Param < rLocParam := by unfold rho5Param s5Param rLocParam; norm_num
  have hpi0_pos : 0 < π ^ 2 * rho0Param ^ 2 := by positivity
  have hpi1_pos : 0 < π ^ 2 * rho1Param ^ 2 := by positivity
  have hpi4_pos : 0 < π ^ 2 * rho4Param ^ 2 := by positivity
  have hpi5_pos : 0 < π ^ 2 * rho5Param ^ 2 := by positivity
  let Goal : Prop :=
    ENNReal.ofReal 1 ≤
      ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2)) * (∫⁻ x in E_void, dccWeight p rho0Param x) +
      ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2)) * (∫⁻ x in E_void, dccWeight p rho1Param x) +
      ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2)) * (∫⁻ x in E_void, dccWeight p rho4Param x) +
      ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2)) * (∫⁻ x in E_void, dccWeight p rho5Param x)
  have hgoal0 : ENNReal.ofReal (dS0Rat * (π ^ 2 * rho0Param ^ 2)) ≤ ∫⁻ x in E_void, dccWeight p rho0Param x → Goal := by
    intro h0; refine le_trans ?_ (le_trans le_self_add (le_trans le_self_add le_self_add))
    calc ENNReal.ofReal 1
        = ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2)) * ENNReal.ofReal (dS0Rat * (π ^ 2 * rho0Param ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by unfold w0Rat dS0Rat; positivity)]
          congr 1; unfold w0Rat dS0Rat; field_simp [hpi0_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 bot_le
  have hgoal1 : ENNReal.ofReal (dS1Rat * (π ^ 2 * rho1Param ^ 2)) ≤ ∫⁻ x in E_void, dccWeight p rho1Param x → Goal := by
    intro h1; refine le_trans ?_ (le_trans le_add_self (le_trans le_self_add le_self_add))
    calc ENNReal.ofReal 1
        = ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2)) * ENNReal.ofReal (dS1Rat * (π ^ 2 * rho1Param ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by unfold w1Rat dS1Rat; positivity)]
          congr 1; unfold w1Rat dS1Rat; field_simp [hpi1_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 bot_le
  have hgoal4 : ENNReal.ofReal (dS4Rat * (π ^ 2 * rho4Param ^ 2)) ≤ ∫⁻ x in E_void, dccWeight p rho4Param x → Goal := by
    intro h4; refine le_trans ?_ (le_trans le_add_self le_self_add)
    calc ENNReal.ofReal 1
        = ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2)) * ENNReal.ofReal (dS4Rat * (π ^ 2 * rho4Param ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by unfold w4Rat dS4Rat; positivity)]
          congr 1; unfold w4Rat dS4Rat; field_simp [hpi4_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 bot_le
  have hgoal5 : ENNReal.ofReal (dS5Rat * (π ^ 2 * rho5Param ^ 2)) ≤ ∫⁻ x in E_void, dccWeight p rho5Param x → Goal := by
    intro h5; refine le_trans ?_ le_add_self
    calc ENNReal.ofReal 1
        = ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2)) * ENNReal.ofReal (dS5Rat * (π ^ 2 * rho5Param ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by unfold w5Rat dS5Rat; positivity)]
          congr 1; unfold w5Rat dS5Rat; field_simp [hpi5_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 bot_le
  rcases host_clean_wedge (g0 := g0) hclean.1 with ⟨n0_1, n0_2, hn0_1, hn0_2, hdot0, hhost_w⟩
  let F5 : Finset (E × (E ≃ₗᵢ[ℝ] E)) :=
    F_all.filter (fun h => h ≠ g0 ∧ (rigidBody h ∩ Metric.ball p rho5Param).Nonempty)
  let F4 : Finset (E × (E ≃ₗᵢ[ℝ] E)) :=
    F5.filter (fun h => (rigidBody h ∩ Metric.ball p rho4Param).Nonempty)
  let F1 : Finset (E × (E ≃ₗᵢ[ℝ] E)) :=
    F4.filter (fun h => (rigidBody h ∩ Metric.ball p rho1Param).Nonempty)
  let F0 : Finset (E × (E ≃ₗᵢ[ℝ] E)) :=
    F1.filter (fun h => (rigidBody h ∩ Metric.ball p rho0Param).Nonempty)
  have hF5_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho5Param, x ∈ rigidBody h → h ∈ F5 :=
    fun h hhP hne x hxB hxh => Finset.mem_filter.mpr ⟨hF_all_cov h hhP ⟨x, hxh, hxB⟩, hne, ⟨x, hxh, hxB⟩⟩
  have hF4_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho4Param, x ∈ rigidBody h → h ∈ F4 :=
    fun h hhP hne x hxB hxh => Finset.mem_filter.mpr
      ⟨hF5_hit h hhP hne x (Metric.ball_subset_ball hrho4_le5 hxB) hxh, ⟨x, hxh, hxB⟩⟩
  have hF1_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho1Param, x ∈ rigidBody h → h ∈ F1 :=
    fun h hhP hne x hxB hxh => Finset.mem_filter.mpr
      ⟨hF4_hit h hhP hne x (Metric.ball_subset_ball hrho1_le4 hxB) hxh, ⟨x, hxh, hxB⟩⟩
  have hF0_hit : ∀ h ∈ P, h ≠ g0 → ∀ x ∈ Metric.ball p rho0Param, x ∈ rigidBody h → h ∈ F0 :=
    fun h hhP hne x hxB hxh => Finset.mem_filter.mpr
      ⟨hF1_hit h hhP hne x (Metric.ball_subset_ball hrho0_le1 hxB) hxh, ⟨x, hxh, hxB⟩⟩
  have hF5_info : ∀ h ∈ F5, h ∈ P ∧ h ≠ g0 ∧ (rigidBody h ∩ Metric.ball p rho5Param).Nonempty := fun h hh => by
    have hm := Finset.mem_filter.mp hh; exact ⟨hF_all_P h hm.1, hm.2.1, hm.2.2⟩
  have hF4_sub5 : F4 ⊆ F5 := Finset.filter_subset _ F5
  have hF1_sub4 : F1 ⊆ F4 := Finset.filter_subset _ F4
  have hF0_sub1 : F0 ⊆ F1 := Finset.filter_subset _ F1
  have hwedge_all : ∀ h ∈ F5, ∃ (n1 n2 q0 : E), ‖n1‖ = 1 ∧ ‖n2‖ = 1 ∧ inner ℝ n1 n2 = -Real.cos thetaTet ∧
      (∀ y : E, inner ℝ (y - q0) n1 = 0 → inner ℝ (y - q0) n2 = 0 → ‖p - q0‖ ≤ ‖p - y‖) ∧
      (∀ y ∈ Metric.ball p rLocParam,
        (y ∈ rigidBody h ↔ inner ℝ (y - q0) n1 ≤ 0 ∧ inner ℝ (y - q0) n2 ≤ 0) ∧
        (y ∈ interior (rigidBody h) ↔ inner ℝ (y - q0) n1 < 0 ∧ inner ℝ (y - q0) n2 < 0)) := fun h hh => by
    rcases hF5_info h hh with ⟨hhP, hne, z, hzR, hzB⟩
    exact neighbor_clean_wedge hP hg0 hhP hne hclean ⟨z, hzR, Metric.ball_subset_ball hrho5_lt_r.le hzB⟩
  choose n1_of n2_of q0_of hn1_of hn2_of hdot_of hmin_of hcls_of using hwedge_all
  by_cases hc0 : F0.card ≤ 1
  · exact hgoal0 (clean_level1_ball0 hP hg0 hclean F_all F0 hF_all_P hF_all_cov
      (fun h hh => ⟨(hF5_info h (hF4_sub5 (hF1_sub4 (hF0_sub1 hh)))).1,
        (hF5_info h (hF4_sub5 (hF1_sub4 (hF0_sub1 hh)))).2.1⟩)
      hF0_hit hn0_1 hn0_2 hdot0 hhost_w hc0)
  by_cases hc1 : F1.card ≤ 2
  · have hcard01 : F0.card ≤ F1.card := Finset.card_le_card hF0_sub1
    have hF0_eq_F1 : F0 = F1 := Finset.eq_of_subset_of_card_le hF0_sub1 (by omega)
    have hc1_eq2 : F1.card = 2 := by omega
    rcases Finset.card_eq_two.mp hc1_eq2 with ⟨g1, g2, hne12, hF1_eq⟩
    have hg1_F5 : g1 ∈ F5 := hF4_sub5 (hF1_sub4 (hF1_eq ▸ by simp))
    have hg2_F5 : g2 ∈ F5 := hF4_sub5 (hF1_sub4 (hF1_eq ▸ by simp))
    by_cases hboth_far : invSinTet * rho0Param ≤ ‖p - q0_of g1 hg1_F5‖ ∧
        invSinTet * rho0Param ≤ ‖p - q0_of g2 hg2_F5‖
    · refine hgoal0 (clean_level2_2a_ball0 hP hg0 (hF5_info g1 hg1_F5).1 (hF5_info g1 hg1_F5).2.1
        (hF5_info g2 hg2_F5).1 (hF5_info g2 hg2_F5).2.1 hne12 hclean F_all hF_all_P hF_all_cov
        (fun h hhP hne x hxB hxh => by
          have := hF0_hit h hhP hne x hxB hxh; rw [hF0_eq_F1, hF1_eq] at this; simpa using this)
        hn0_1 hn0_2 hdot0 hhost_w
        (hn1_of g1 hg1_F5) (hn2_of g1 hg1_F5) (hdot_of g1 hg1_F5) (hmin_of g1 hg1_F5) (hcls_of g1 hg1_F5)
        (hn1_of g2 hg2_F5) (hn2_of g2 hg2_F5) (hdot_of g2 hg2_F5) (hmin_of g2 hg2_F5) (hcls_of g2 hg2_F5)
        hboth_far.1 hboth_far.2)
    · push Not at hboth_far
      by_cases h1 : ‖p - q0_of g1 hg1_F5‖ < invSinTet * rho0Param
      · exact hgoal1 (clean_level2_2b_ball1 hP hg0 (hF5_info g1 hg1_F5).1 (hF5_info g1 hg1_F5).2.1
          (hF5_info g2 hg2_F5).1 (hF5_info g2 hg2_F5).2.1 hne12 hclean F_all F1 hF_all_P hF_all_cov
          hF1_eq hF1_hit hn0_1 hn0_2 hdot0 hhost_w
          (hn1_of g1 hg1_F5) (hn2_of g1 hg1_F5) (hdot_of g1 hg1_F5) (hcls_of g1 hg1_F5) h1)
      · push Not at h1
        exact hgoal1 (clean_level2_2b_ball1 hP hg0 (hF5_info g2 hg2_F5).1 (hF5_info g2 hg2_F5).2.1
          (hF5_info g1 hg1_F5).1 (hF5_info g1 hg1_F5).2.1 hne12.symm hclean F_all F1 hF_all_P hF_all_cov
          (by rw [hF1_eq, Finset.pair_comm]) hF1_hit hn0_1 hn0_2 hdot0 hhost_w
          (hn1_of g2 hg2_F5) (hn2_of g2 hg2_F5) (hdot_of g2 hg2_F5) (hcls_of g2 hg2_F5) (hboth_far h1))
  by_cases hc4 : F4.card ≤ 3
  · have hcard14 : F1.card ≤ F4.card := Finset.card_le_card hF1_sub4
    have hF1_eq_F4 : F1 = F4 := Finset.eq_of_subset_of_card_le hF1_sub4 (by omega)
    have hc4_eq3 : F4.card = 3 := by omega
    by_cases hall_far : ∀ h (hh : h ∈ F4), invSinTet * rho1Param ≤ ‖p - q0_of h (hF4_sub5 hh)‖
    · apply hgoal1
      have hinf := clean_pure_infcap_bound hP hg0 hclean F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w
        hrho1_pos (le_trans hrho1_le4 hrho4_le5) F4
        (fun h hh => ⟨(hF5_info h (hF4_sub5 hh)).1, (hF5_info h (hF4_sub5 hh)).2.1⟩)
        (fun h hhP hne x hxB hxh => hF1_sub4 (hF1_hit h hhP hne x hxB hxh))
        (fun h hh => n1_of h (hF4_sub5 hh)) (fun h hh => n2_of h (hF4_sub5 hh)) (fun h hh => q0_of h (hF4_sub5 hh))
        (fun h hh => hn1_of h (hF4_sub5 hh)) (fun h hh => hn2_of h (hF4_sub5 hh)) (fun h hh => hdot_of h (hF4_sub5 hh))
        (fun h hh => hmin_of h (hF4_sub5 hh)) (fun h hh => hcls_of h (hF4_sub5 hh)) hall_far
      exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right dS1Rat_le_infcap hpi1_pos.le)) hinf
    · let distF4 : E × (E ≃ₗᵢ[ℝ] E) → ℝ := fun g => if h : g ∈ F5 then ‖p - q0_of g h‖ else 0
      rcases finset_card_eq_three_sorted hc4_eq3 distF4 with ⟨g1, g2, g3, h12, h13, h23, hF4_eq, hd12', hd23'⟩
      have h1 : g1 ∈ F5 := hF4_sub5 (hF4_eq ▸ by simp)
      have h2 : g2 ∈ F5 := hF4_sub5 (hF4_eq ▸ by simp)
      have h3 : g3 ∈ F5 := hF4_sub5 (hF4_eq ▸ by simp)
      have hd12 : ‖p - q0_of g1 h1‖ ≤ ‖p - q0_of g2 h2‖ := by simpa [distF4, h1, h2] using hd12'
      have hd23 : ‖p - q0_of g2 h2‖ ≤ ‖p - q0_of g3 h3‖ := by simpa [distF4, h2, h3] using hd23'
      have hd1_lt : ‖p - q0_of g1 h1‖ < invSinTet * rho1Param := by
        push Not at hall_far; rcases hall_far with ⟨gx, hgx4, hgx_lt⟩
        rw [hF4_eq] at hgx4; simp only [Finset.mem_insert, Finset.mem_singleton] at hgx4
        rcases hgx4 with rfl | rfl | rfl <;> linarith only [hd12, hd23, hgx_lt]
      have hhit_F1 : ∀ g ∈ F4, (rigidBody g ∩ Metric.ball p rho1Param).Nonempty := fun g hg => by
        have hm : g ∈ F1 := hF1_eq_F4.symm ▸ hg
        dsimp only [F1] at hm
        exact (Finset.mem_filter.mp hm).2
      rcases clean_level3_peel hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
          (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
          h12 h13 h23 hclean hn0_1 hn0_2 hdot0 hhost_w
          (hhit_F1 g2 (hF4_eq ▸ by simp)) (hhit_F1 g3 (hF4_eq ▸ by simp))
          (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
          (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hmin_of g2 h2) (hcls_of g2 h2)
          (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hmin_of g3 h3) (hcls_of g3 h3)
          hd1_lt hd23 with ⟨hd2_lt, hd3_lt⟩
      exact hgoal4 (clean_level3_ball4 hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
        (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
        h12 h13 h23 hclean F_all F4 hF_all_P hF_all_cov hF4_eq hF4_hit hn0_1 hn0_2 hdot0 hhost_w
        (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
        (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hcls_of g2 h2)
        (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hcls_of g3 h3)
        hd12 hd23 hd1_lt hd2_lt hd3_lt)
  by_cases hc5_ge5 : 5 ≤ F5.card
  · exact (clean_level5_contra hP hg0 hclean F4 F5 hF4_sub5 hF5_info
      (fun h hh => (Finset.mem_filter.mp hh).2) hn0_1 hn0_2 hdot0 hhost_w (by omega) hc5_ge5).elim
  have hcard45 : F4.card ≤ F5.card := Finset.card_le_card hF4_sub5
  have hF4_eq_F5 : F4 = F5 := Finset.eq_of_subset_of_card_le hF4_sub5 (by omega)
  have hc5_eq4 : F5.card = 4 := by omega
  by_cases hall_far : ∀ h (hh : h ∈ F5), invSinTet * rho4Param ≤ ‖p - q0_of h hh‖
  · apply hgoal4
    have hinf := clean_pure_infcap_bound hP hg0 hclean F_all hF_all_P hF_all_cov hn0_1 hn0_2 hdot0 hhost_w
      hrho4_pos hrho4_le5 F5 (fun h hh => ⟨(hF5_info h hh).1, (hF5_info h hh).2.1⟩)
      (fun h hhP hne x hxB hxh => hF4_sub5 (hF4_hit h hhP hne x hxB hxh))
      n1_of n2_of q0_of hn1_of hn2_of hdot_of hmin_of hcls_of hall_far
    exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right dS4Rat_le_infcap hpi4_pos.le)) hinf
  · let distF5 : E × (E ≃ₗᵢ[ℝ] E) → ℝ := fun g => if h : g ∈ F5 then ‖p - q0_of g h‖ else 0
    rcases finset_card_eq_four_sorted hc5_eq4 distF5 with
      ⟨g1, g2, g3, g4, h12, h13, h14, h23, h24, h34, hF5_eq, hd12', hd23', hd34'⟩
    have h1 : g1 ∈ F5 := hF5_eq ▸ by simp
    have h2 : g2 ∈ F5 := hF5_eq ▸ by simp
    have h3 : g3 ∈ F5 := hF5_eq ▸ by simp
    have h4 : g4 ∈ F5 := hF5_eq ▸ by simp
    have hd12 : ‖p - q0_of g1 h1‖ ≤ ‖p - q0_of g2 h2‖ := by simpa [distF5, h1, h2] using hd12'
    have hd23 : ‖p - q0_of g2 h2‖ ≤ ‖p - q0_of g3 h3‖ := by simpa [distF5, h2, h3] using hd23'
    have hd34 : ‖p - q0_of g3 h3‖ ≤ ‖p - q0_of g4 h4‖ := by simpa [distF5, h3, h4] using hd34'
    have hd1_lt : ‖p - q0_of g1 h1‖ < invSinTet * rho4Param := by
      push Not at hall_far; rcases hall_far with ⟨gx, hgx5, hgx_lt⟩
      rw [hF5_eq] at hgx5; simp only [Finset.mem_insert, Finset.mem_singleton] at hgx5
      rcases hgx5 with rfl | rfl | rfl | rfl <;> linarith only [hd12, hd23, hd34, hgx_lt]
    have hhit_F4 : ∀ g ∈ F5, (rigidBody g ∩ Metric.ball p rho4Param).Nonempty := fun g hg => by
      have hm : g ∈ F4 := hF4_eq_F5.symm ▸ hg
      dsimp only [F4] at hm
      exact (Finset.mem_filter.mp hm).2
    have hd2_lt := clean_level4_peel_d2 hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
      (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
      (hF5_info g4 h4).1 (hF5_info g4 h4).2.1 h12 h13 h14 h23 h24 h34
      hclean hn0_1 hn0_2 hdot0 hhost_w (hhit_F4 g2 h2) (hhit_F4 g3 h3) (hhit_F4 g4 h4)
      (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
      (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hmin_of g2 h2) (hcls_of g2 h2)
      (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hmin_of g3 h3) (hcls_of g3 h3)
      (hn1_of g4 h4) (hn2_of g4 h4) (hdot_of g4 h4) (hmin_of g4 h4) (hcls_of g4 h4)
      hd1_lt hd23 hd34
    have hd3_lt := clean_level4_peel_d3 hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
      (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
      (hF5_info g4 h4).1 (hF5_info g4 h4).2.1 h12 h13 h14 h23 h24 h34
      hclean hn0_1 hn0_2 hdot0 hhost_w (hhit_F4 g3 h3) (hhit_F4 g4 h4)
      (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
      (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hcls_of g2 h2)
      (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hmin_of g3 h3) (hcls_of g3 h3)
      (hn1_of g4 h4) (hn2_of g4 h4) (hdot_of g4 h4) (hmin_of g4 h4) (hcls_of g4 h4)
      hd1_lt hd2_lt hd34
    have hd4_lt := clean_level4_peel_d4 hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
      (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
      (hF5_info g4 h4).1 (hF5_info g4 h4).2.1 h12 h13 h14 h23 h24 h34
      hclean hn0_1 hn0_2 hdot0 hhost_w (hhit_F4 g4 h4)
      (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
      (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hcls_of g2 h2)
      (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hcls_of g3 h3)
      (hn1_of g4 h4) (hn2_of g4 h4) (hdot_of g4 h4) (hmin_of g4 h4) (hcls_of g4 h4)
      hd1_lt hd2_lt hd3_lt
    exact hgoal5 (clean_level4_ball5 hP hg0 (hF5_info g1 h1).1 (hF5_info g1 h1).2.1
      (hF5_info g2 h2).1 (hF5_info g2 h2).2.1 (hF5_info g3 h3).1 (hF5_info g3 h3).2.1
      (hF5_info g4 h4).1 (hF5_info g4 h4).2.1 h12 h13 h14 h23 h24 h34
      hclean F_all F5 hF_all_P hF_all_cov hF5_eq hF5_hit hn0_1 hn0_2 hdot0 hhost_w
      (hn1_of g1 h1) (hn2_of g1 h1) (hdot_of g1 h1) (hcls_of g1 h1)
      (hn1_of g2 h2) (hn2_of g2 h2) (hdot_of g2 h2) (hcls_of g2 h2)
      (hn1_of g3 h3) (hn2_of g3 h3) (hdot_of g3 h3) (hcls_of g3 h3)
      (hn1_of g4 h4) (hn2_of g4 h4) (hdot_of g4 h4) (hcls_of g4 h4)
      hd12 hd23 hd34 hd1_lt hd2_lt hd3_lt hd4_lt)

end TetrahedronPacking
