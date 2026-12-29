module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue


@[expose] public section

namespace TetrahedronPacking

open Real


theorem pi_gt_rat : (3141592 : ℝ) / 1000000 < π := by
  have h := Real.pi_gt_d6; norm_num at h ⊢; linarith

theorem pi_lt_rat : π < (3141593 : ℝ) / 1000000 := by
  have h := Real.pi_lt_d6; norm_num at h ⊢; linarith

theorem sqrt_two_gt : (1414213 : ℝ) / 1000000 < √2 := by
  have h : ((1414213 : ℝ) / 1000000) ^ 2 < (√2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

theorem sqrt_two_lt : √2 < (14142136 : ℝ) / 10000000 := by
  have h : (√2) ^ 2 < ((14142136 : ℝ) / 10000000) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

theorem sqrt_three_gt : (1732050 : ℝ) / 1000000 < √3 := by
  have h : ((1732050 : ℝ) / 1000000) ^ 2 < (√3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

theorem sqrt_three_lt : √3 < (1732051 : ℝ) / 1000000 := by
  have h : (√3) ^ 2 < ((1732051 : ℝ) / 1000000) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

theorem inv_sqrt_three_gt : (577350 : ℝ) / 1000000 < 1 / √3 := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs]; nlinarith [sqrt_three_lt]

theorem inv_sqrt_three_lt : 1 / √3 < (577351 : ℝ) / 1000000 := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hs]; nlinarith [sqrt_three_gt]


private lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf0 : 0 ≤ f 0) (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t).deriv]; exact hf' t (by simpa using interior_subset ht))
  exact le_trans hf0 (hmono le_rfl hx hx)

theorem cos_ge_t2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (fun t => by
      have h1 : HasDerivAt (fun s => (1 : ℝ) - s ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (by simp) (fun t ht => by linarith [hsin t ht]) x hx
  linarith

theorem sin_ge_t3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1; norm_num; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (by simp) (fun t ht => by linarith [cos_ge_t2 ht]) x hx
  linarith

theorem cos_le_t4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t => by
      have h1 : HasDerivAt (fun s => (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (by simp) (fun t ht => by linarith [sin_ge_t3 ht]) x hx
  linarith

theorem sin_le_t5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120) using 1; norm_num; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht => by linarith [cos_le_t4 ht]) x hx
  linarith

theorem cos_ge_t6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      have h1 : HasDerivAt (fun s => (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (by simp) (fun t ht => by linarith [sin_le_t5 ht]) x hx
  linarith

theorem sin_ge_t7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040) using 1
        norm_num; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (by simp) (fun t ht => by linarith [cos_ge_t6 ht]) x hx
  linarith

theorem cos_le_t8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ =>
          (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (by simp) (fun t ht => by linarith [sin_ge_t7 ht]) x hx
  linarith

theorem arcsin_le_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.arcsin t ≤ t + t ^ 3 / 2 := by
  set y : ℝ := t + t ^ 3 / 2
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy_half : y ≤ π / 2 := by
    have ht3 : t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht1 3
    have : y ≤ 1 / 2 + (1 / 2) ^ 3 / 2 := by dsimp only [y]; linarith
    linarith [pi_gt_rat]
  have hsin_ge : t ≤ Real.sin y := by
    have h1 := sin_ge_t3 hy0
    have hdiff : y - y ^ 3 / 6 - t =
        t ^ 3 * (1 / 3 - t ^ 2 / 4 - t ^ 4 / 8 - t ^ 6 / 48) := by dsimp only [y]; ring
    have hpoly : 0 ≤ 1 / 3 - t ^ 2 / 4 - t ^ 4 / 8 - t ^ 6 / 48 := by
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      have ht4 : t ^ 4 ≤ 1 / 16 := by nlinarith
      have ht6 : t ^ 6 ≤ 1 / 64 := by nlinarith
      linarith
    have hprod : 0 ≤ t ^ 3 * (1 / 3 - t ^ 2 / 4 - t ^ 4 / 8 - t ^ 6 / 48) :=
      mul_nonneg (by positivity) hpoly
    linarith
  rw [← Real.arcsin_sin (by linarith : -(π / 2) ≤ y) hy_half]
  exact Real.arcsin_le_arcsin hsin_ge


noncomputable def thetaTet : ℝ := Real.arccos (1 / 3 : ℝ)
noncomputable def alphaTet : ℝ := thetaTet / (2 * π)
noncomputable def omegaVTet : ℝ := (3 * thetaTet - π) / (4 * π)
noncomputable def c1Tet : ℝ := Real.sin (thetaTet / 2) / 2
noncomputable def fCC (t : ℝ) : ℝ := (Real.arccos t - t * Real.sqrt (1 - t ^ 2)) / π

theorem thetaTet_eq_half_pi_sub_arcsin : thetaTet = π / 2 - Real.arcsin (1 / 3 : ℝ) :=
  Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3 : ℝ)

theorem arcsin_one_third_gt : (339836 : ℝ) / 1000000 < Real.arcsin (1 / 3 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 339836 / 1000000 := by norm_num
  have hsin_le := sin_le_t5 hx0
  have h1 : (339836 / 1000000 : ℝ) - (339836 / 1000000 : ℝ) ^ 3 / 6 +
      (339836 / 1000000 : ℝ) ^ 5 / 120 < 1 / 3 := by norm_num
  have hlt : Real.sin (339836 / 1000000 : ℝ) < 1 / 3 := lt_of_le_of_lt hsin_le h1
  rw [← Real.arcsin_sin (x := (339836 / 1000000 : ℝ)) (by linarith [pi_gt_rat]) (by linarith [pi_gt_rat])]
  exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hlt (by norm_num)

theorem arcsin_one_third_lt : Real.arcsin (1 / 3 : ℝ) < (339838 : ℝ) / 1000000 := by
  have hx0 : (0 : ℝ) ≤ 339838 / 1000000 := by norm_num
  have hsin_ge := sin_ge_t7 hx0
  have h1 : (1 / 3 : ℝ) < (339838 / 1000000 : ℝ) - (339838 / 1000000 : ℝ) ^ 3 / 6 +
      (339838 / 1000000 : ℝ) ^ 5 / 120 - (339838 / 1000000 : ℝ) ^ 7 / 5040 := by norm_num
  have hlt : (1 / 3 : ℝ) < Real.sin (339838 / 1000000 : ℝ) := lt_of_lt_of_le h1 hsin_ge
  rw [← Real.arcsin_sin (x := (339838 / 1000000 : ℝ)) (by linarith [pi_gt_rat]) (by linarith [pi_gt_rat])]
  exact Real.arcsin_lt_arcsin (by norm_num) hlt (Real.sin_le_one _)

theorem thetaTet_gt : (1230958 : ℝ) / 1000000 < thetaTet := by
  rw [thetaTet_eq_half_pi_sub_arcsin]; linarith [pi_gt_rat, arcsin_one_third_lt]

theorem thetaTet_lt : thetaTet < (1230961 : ℝ) / 1000000 := by
  rw [thetaTet_eq_half_pi_sub_arcsin]; linarith [pi_lt_rat, arcsin_one_third_gt]

theorem thetaTet_pos : 0 < thetaTet := by linarith [thetaTet_gt]
theorem thetaTet_lt_half_pi : thetaTet < π / 2 := by
  rw [thetaTet_eq_half_pi_sub_arcsin]; linarith [arcsin_one_third_gt]
theorem thetaTet_lt_pi : thetaTet < π := by linarith [thetaTet_lt_half_pi, pi_gt_rat]

theorem alphaTet_gt : (1959130 : ℝ) / 10000000 < alphaTet := by
  unfold alphaTet
  have h2pi : (0 : ℝ) < 2 * π := by linarith [pi_gt_rat]
  rw [lt_div_iff₀ h2pi]; nlinarith [thetaTet_gt, pi_lt_rat]

theorem alphaTet_lt : alphaTet < (1959136 : ℝ) / 10000000 := by
  unfold alphaTet
  have h2pi : (0 : ℝ) < 2 * π := by linarith [pi_gt_rat]
  rw [div_lt_iff₀ h2pi]; nlinarith [thetaTet_lt, pi_gt_rat]

theorem omegaVTet_eq : omegaVTet = (3 / 2) * alphaTet - 1 / 4 := by
  unfold omegaVTet alphaTet; field_simp [Real.pi_ne_zero]; ring

theorem omegaVTet_gt : (438695 : ℝ) / 10000000 < omegaVTet := by
  rw [omegaVTet_eq]; linarith [alphaTet_gt]

theorem cos_thetaTet : Real.cos thetaTet = 1 / 3 :=
  Real.cos_arccos (by norm_num) (by norm_num)

theorem sin_half_thetaTet_eq : Real.sin (thetaTet / 2) = 1 / √3 := by
  have hcos := cos_thetaTet
  have h2 : Real.cos thetaTet = 1 - 2 * Real.sin (thetaTet / 2) ^ 2 := by
    have := Real.cos_two_mul' (thetaTet / 2)
    have hsq := Real.sin_sq_add_cos_sq (thetaTet / 2)
    rw [show 2 * (thetaTet / 2) = thetaTet by ring] at this; linarith
  have hsq : Real.sin (thetaTet / 2) ^ 2 = (1 / √3) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  have hnn1 : 0 ≤ Real.sin (thetaTet / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [thetaTet_pos]) (by linarith [thetaTet_lt_pi, pi_gt_rat])
  have hnn2 : 0 ≤ (1 : ℝ) / √3 := by positivity
  nlinarith

theorem sin_thetaTet_eq : Real.sin thetaTet = 2 * √2 / 3 := by
  have hsq : Real.sin thetaTet ^ 2 = (2 * √2 / 3) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq thetaTet
    rw [cos_thetaTet] at h1
    have h2 : (2 * √2 / 3) ^ 2 = 8 / 9 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    linarith
  have hnn1 : 0 ≤ Real.sin thetaTet :=
    Real.sin_nonneg_of_nonneg_of_le_pi thetaTet_pos.le thetaTet_lt_pi.le
  have hnn2 : 0 ≤ 2 * √2 / 3 := by positivity
  nlinarith

theorem c1Tet_gt : (288675 : ℝ) / 1000000 < c1Tet := by
  unfold c1Tet; rw [sin_half_thetaTet_eq]; linarith [inv_sqrt_three_gt]

theorem c1Tet_lt : c1Tet < (288676 : ℝ) / 1000000 := by
  unfold c1Tet; rw [sin_half_thetaTet_eq]; linarith [inv_sqrt_three_lt]


noncomputable def cUpTet (g : ℝ) : ℝ :=
  1 / 4 + ((Real.arcsin (g / (2 * √2 * Real.sqrt (1 - g ^ 2))) /
    (g / (2 * √2 * Real.sqrt (1 - g ^ 2)))) /
    (2 * √2 * Real.sqrt (1 - g ^ 2))) / (4 * π) * g

noncomputable def cUp1Rat : ℝ := 264 / 1000
noncomputable def cUp4Rat : ℝ := 277 / 1000
noncomputable def cUp5Rat : ℝ := 252 / 1000

private lemma cUpTet_le_of_cubic {g d_lo : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hd_pos : 0 < d_lo) (hd_le : d_lo ≤ 2 * √2 * Real.sqrt (1 - g ^ 2))
    (ht_half : g / d_lo ≤ 1 / 2) :
    cUpTet g ≤ 1 / 4 + ((1 + (g / d_lo) ^ 2 / 2) / d_lo) / (4 * π) * g := by
  set d : ℝ := 2 * √2 * Real.sqrt (1 - g ^ 2)
  have hd_pos' : 0 < d := lt_of_lt_of_le hd_pos hd_le
  set tm : ℝ := g / d
  have htm_pos : 0 < tm := div_pos hg0 hd_pos'
  have htm_le : tm ≤ g / d_lo := div_le_div_of_nonneg_left hg0.le hd_pos hd_le
  have htm_half : tm ≤ 1 / 2 := le_trans htm_le ht_half
  have hasin : Real.arcsin tm / tm ≤ 1 + tm ^ 2 / 2 := by
    rw [div_le_iff₀ htm_pos]
    have h1 := arcsin_le_cubic htm_pos.le htm_half
    linarith [show (1 + tm ^ 2 / 2) * tm = tm + tm ^ 3 / 2 by ring]
  have h1 : Real.arcsin tm / tm ≤ 1 + (g / d_lo) ^ 2 / 2 := by
    have : tm ^ 2 ≤ (g / d_lo) ^ 2 := by nlinarith [htm_pos, htm_le]
    linarith
  have h2 : (Real.arcsin tm / tm) / d ≤ (1 + (g / d_lo) ^ 2 / 2) / d_lo := by
    calc (Real.arcsin tm / tm) / d
        ≤ (1 + (g / d_lo) ^ 2 / 2) / d := div_le_div_of_nonneg_right h1 hd_pos'.le
      _ ≤ (1 + (g / d_lo) ^ 2 / 2) / d_lo :=
          div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
  unfold cUpTet
  have h4pi : 0 < 4 * π := by positivity
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 h4pi.le) hg0.le
  dsimp only [tm, d] at h3
  linarith

theorem cUpTet_gLim1_le : cUpTet gLim1Param ≤ cUp1Rat := by
  have hd_le : (2566 : ℝ) / 1000 ≤ 2 * √2 * Real.sqrt (1 - gLim1Param ^ 2) := by
    have hsq : ((2566 : ℝ) / 1000) ^ 2 ≤ (2 * √2 * Real.sqrt (1 - gLim1Param ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by unfold gLim1Param; norm_num)]
      unfold gLim1Param; norm_num
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2) (Real.sqrt_nonneg (1 - gLim1Param ^ 2))]
  have h1 := cUpTet_le_of_cubic (g := gLim1Param) (d_lo := 2566 / 1000)
    (by unfold gLim1Param; norm_num) (by unfold gLim1Param; norm_num) (by norm_num) hd_le
    (by unfold gLim1Param; norm_num)
  unfold gLim1Param at h1 ⊢; unfold cUp1Rat
  have h2 : ((1 + (42 / 100 / (2566 / 1000)) ^ 2 / 2) / (2566 / 1000)) / (4 * π) * (42 / 100) ≤ 14 / 1000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith [pi_gt_rat]
  linarith

theorem cUpTet_gLim4_le : cUpTet gLim4Param ≤ cUp4Rat := by
  have hd_le : (2124 : ℝ) / 1000 ≤ 2 * √2 * Real.sqrt (1 - gLim4Param ^ 2) := by
    have hsq : ((2124 : ℝ) / 1000) ^ 2 ≤ (2 * √2 * Real.sqrt (1 - gLim4Param ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by unfold gLim4Param; norm_num)]
      unfold gLim4Param; norm_num
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2) (Real.sqrt_nonneg (1 - gLim4Param ^ 2))]
  have h1 := cUpTet_le_of_cubic (g := gLim4Param) (d_lo := 2124 / 1000)
    (by unfold gLim4Param; norm_num) (by unfold gLim4Param; norm_num) (by norm_num) hd_le
    (by unfold gLim4Param; norm_num)
  unfold gLim4Param at h1 ⊢; unfold cUp4Rat
  have h2 : ((1 + (66 / 100 / (2124 / 1000)) ^ 2 / 2) / (2124 / 1000)) / (4 * π) * (66 / 100) ≤ 27 / 1000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith [pi_gt_rat]
  linarith

theorem cUpTet_gLim5_le : cUpTet gLim5Param ≤ cUp5Rat := by
  have hd_le : (2823 : ℝ) / 1000 ≤ 2 * √2 * Real.sqrt (1 - gLim5Param ^ 2) := by
    have hsq : ((2823 : ℝ) / 1000) ^ 2 ≤ (2 * √2 * Real.sqrt (1 - gLim5Param ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by unfold gLim5Param; norm_num)]
      unfold gLim5Param; norm_num
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2) (Real.sqrt_nonneg (1 - gLim5Param ^ 2))]
  have h1 := cUpTet_le_of_cubic (g := gLim5Param) (d_lo := 2823 / 1000)
    (by unfold gLim5Param; norm_num) (by unfold gLim5Param; norm_num) (by norm_num) hd_le
    (by unfold gLim5Param; norm_num)
  unfold gLim5Param at h1 ⊢; unfold cUp5Rat
  have h2 : ((1 + (6 / 100 / (2823 / 1000)) ^ 2 / 2) / (2823 / 1000)) / (4 * π) * (6 / 100) ≤ 2 / 1000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * π)]
    nlinarith [pi_gt_rat]
  linarith


lemma arccos_lt_of_cos_lt {t y : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ π) (ht1 : t ≤ 1)
    (hcos : Real.cos y < t) : Real.arccos t < y := by
  rw [← Real.arccos_cos hy0 hypi]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos y) hcos ht1

lemma arccos_gt_of_cos_gt {t y : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ π) (ht0 : -1 ≤ t)
    (hcos : t < Real.cos y) : y < Real.arccos t := by
  rw [← Real.arccos_cos hy0 hypi]
  exact Real.arccos_lt_arccos ht0 hcos (Real.cos_le_one y)

theorem fCC_antitone : AntitoneOn fCC (Set.Icc (0 : ℝ) 1) := by
  have hderiv_fCC : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt fCC ((-2 * Real.sqrt (1 - x ^ 2)) / π) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd_acos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) x :=
      Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])
    have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
      exact h1.sqrt h1x.ne'
    unfold fCC
    convert (hd_acos.sub ((hasDerivAt_id' x).mul hd_sq)).div_const π using 1
    have hspos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
    have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
    field_simp [hspos.ne', Real.pi_ne_zero]; nlinarith [hsq]
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · unfold fCC
    exact ((Real.continuous_arccos.sub
      (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).div_const π).continuousOn
  · intro x hx; rw [interior_Icc] at hx; exact (hderiv_fCC x hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx; rw [(hderiv_fCC x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]) Real.pi_pos.le

theorem fCC_inv_sqrt_three_lt : fCC (1 / √3) < (154036 : ℝ) / 1000000 := by
  have hy : Real.arccos (1 / √3) < (95532 : ℝ) / 100000 := by
    apply arccos_lt_of_cos_lt (by norm_num) (by linarith [pi_gt_rat]) (by linarith [inv_sqrt_three_lt])
    have h1 := cos_le_t8 (x := (95532 : ℝ) / 100000) (by norm_num)
    have h2 : (1 : ℝ) - ((95532 : ℝ) / 100000) ^ 2 / 2 + ((95532 : ℝ) / 100000) ^ 4 / 24 -
        ((95532 : ℝ) / 100000) ^ 6 / 720 + ((95532 : ℝ) / 100000) ^ 8 / 40320 <
        577350 / 1000000 := by norm_num
    linarith [inv_sqrt_three_gt]
  have hprod : (1 / √3) * Real.sqrt (1 - (1 / √3) ^ 2) = √2 / 3 := by
    have hsq3 : (1 / √3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq3]
    have hsq : ((1 / √3) * Real.sqrt (1 - 1 / 3)) ^ 2 = (√2 / 3) ^ 2 := by
      rw [mul_pow, hsq3, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 3)) (Real.sqrt_nonneg (1 - 1 / 3 : ℝ)),
      Real.sqrt_nonneg 2]
  unfold fCC; rw [hprod, div_lt_iff₀ Real.pi_pos]
  nlinarith [hy, sqrt_two_gt, pi_gt_rat]

noncomputable def psiStarTet : ℝ := π / 2 - thetaTet / 4

noncomputable def rStarTet : ℝ := fCC (Real.cos psiStarTet) / ((1 - Real.cos psiStarTet) / 2)

theorem psiStarTet_gt : (1263055 : ℝ) / 1000000 < psiStarTet := by
  unfold psiStarTet; linarith [pi_gt_rat, thetaTet_lt]

theorem psiStarTet_lt : psiStarTet < (1263058 : ℝ) / 1000000 := by
  unfold psiStarTet; linarith [pi_lt_rat, thetaTet_gt]

theorem cos_psiStarTet_gt : (302900 : ℝ) / 1000000 < Real.cos psiStarTet := by
  unfold psiStarTet
  rw [Real.cos_pi_div_two_sub]
  have hlt : (307739 : ℝ) / 1000000 < thetaTet / 4 := by linarith [thetaTet_gt]
  have h1 : Real.sin (307739 / 1000000 : ℝ) < Real.sin (thetaTet / 4) :=
    Real.strictMonoOn_sin ⟨by linarith [pi_gt_rat], by linarith [pi_gt_rat]⟩
      ⟨by linarith [thetaTet_pos, pi_gt_rat], by linarith [thetaTet_lt, pi_gt_rat]⟩ hlt
  have h2 := sin_ge_t7 (x := (307739 : ℝ) / 1000000) (by norm_num)
  have h3 : (302900 : ℝ) / 1000000 < (307739 / 1000000 : ℝ) - (307739 / 1000000 : ℝ) ^ 3 / 6 +
      (307739 / 1000000 : ℝ) ^ 5 / 120 - (307739 / 1000000 : ℝ) ^ 7 / 5040 := by norm_num
  linarith

theorem cos_psiStarTet_lt : Real.cos psiStarTet < (302910 : ℝ) / 1000000 := by
  have h1 : Real.cos psiStarTet < Real.cos (1263055 / 1000000 : ℝ) :=
    Real.strictAntiOn_cos ⟨by norm_num, by linarith [pi_gt_rat]⟩
      ⟨by linarith [psiStarTet_gt], by linarith [psiStarTet_lt, pi_gt_rat]⟩ psiStarTet_gt
  have h2 := cos_le_t8 (x := (1263055 : ℝ) / 1000000) (by norm_num)
  have h3 : (1 : ℝ) - ((1263055 : ℝ) / 1000000) ^ 2 / 2 + ((1263055 : ℝ) / 1000000) ^ 4 / 24 -
      ((1263055 : ℝ) / 1000000) ^ 6 / 720 + ((1263055 : ℝ) / 1000000) ^ 8 / 40320 <
      302910 / 1000000 := by norm_num
  linarith

theorem sin_psiStarTet_gt : (953000 : ℝ) / 1000000 < Real.sin psiStarTet := by
  have hsq : Real.sin psiStarTet ^ 2 = 1 - Real.cos psiStarTet ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq psiStarTet]
  have hnn : 0 ≤ Real.sin psiStarTet :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [psiStarTet_gt]) (by linarith [psiStarTet_lt, pi_gt_rat])
  nlinarith [cos_psiStarTet_gt, cos_psiStarTet_lt]

theorem rStarTet_lt : rStarTet < (890 : ℝ) / 1000 := by
  have hfc : fCC (Real.cos psiStarTet) = (psiStarTet - Real.sin psiStarTet * Real.cos psiStarTet) / π := by
    unfold fCC
    rw [Real.arccos_cos (by linarith [psiStarTet_gt]) (by linarith [psiStarTet_lt, pi_gt_rat])]
    have hsq : Real.sqrt (1 - Real.cos psiStarTet ^ 2) = Real.sin psiStarTet := by
      have : 1 - Real.cos psiStarTet ^ 2 = Real.sin psiStarTet ^ 2 := by linarith [Real.sin_sq_add_cos_sq psiStarTet]
      rw [this, Real.sqrt_sq (by linarith [sin_psiStarTet_gt])]
    rw [hsq]; ring
  unfold rStarTet; rw [hfc]
  have hden : 0 < (1 - Real.cos psiStarTet) / 2 := by linarith [cos_psiStarTet_lt]
  rw [div_lt_iff₀ hden, div_lt_iff₀ Real.pi_pos]
  nlinarith [psiStarTet_lt, sin_psiStarTet_gt, cos_psiStarTet_gt, cos_psiStarTet_lt, pi_gt_rat]

theorem inf_cap_deriv_pos : rStarTet / 2 < (2 / π) * Real.sin psiStarTet := by
  have h1 : (45 / 100 : ℝ) < (2 / π) * Real.sin psiStarTet := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    nlinarith [sin_psiStarTet_gt, pi_lt_rat]
  linarith [rStarTet_lt]


noncomputable def invSinTet : ℝ := 3 / (2 * √2)

theorem invSinTet_gt : (1060660 : ℝ) / 1000000 < invSinTet := by
  unfold invSinTet
  have hs2 : (0 : ℝ) < 2 * √2 := by positivity
  rw [lt_div_iff₀ hs2]; ring_nf; linarith [sqrt_two_lt]

theorem invSinTet_lt : invSinTet < (1060661 : ℝ) / 1000000 := by
  unfold invSinTet
  have hs2 : (0 : ℝ) < 2 * √2 := by positivity
  rw [div_lt_iff₀ hs2]; ring_nf; linarith [sqrt_two_gt]

noncomputable def r01Param : ℝ := cUp1Rat * invSinTet * s0Param / ((1 / 2 - 2 * alphaTet) * s1Param)
noncomputable def e23Param : ℝ := invSinTet * (1 + c1Tet * invSinTet) / (2 * alphaTet)
noncomputable def e33Param : ℝ :=
  invSinTet * (1 + 2 * c1Tet * (invSinTet + e23Param)) / (2 * (3 * alphaTet - 1 / 2))
noncomputable def r04Param : ℝ :=
  cUp4Rat * (invSinTet + e23Param + e33Param) * s1Param / ((1 - 4 * alphaTet) * s4Param)
noncomputable def e24Param : ℝ :=
  invSinTet * (3 + 2 * c1Tet * invSinTet) / (2 * (2 * alphaTet + 1 / 2))
noncomputable def e34Param : ℝ :=
  invSinTet * (2 + 2 * c1Tet * (invSinTet + e24Param)) / (6 * alphaTet)
noncomputable def e44Param : ℝ :=
  invSinTet * (1 + 2 * c1Tet * (invSinTet + e24Param + e34Param)) / (2 * (4 * alphaTet - 1 / 2))
noncomputable def r05Param : ℝ :=
  cUp5Rat * (invSinTet + e24Param + e34Param + e44Param) * s4Param / ((1 - 5 * alphaTet) * s5Param)

noncomputable def dS0Rat : ℝ := 150000 / 1000000
noncomputable def dS1Rat : ℝ := 18000 / 1000000
noncomputable def dS4Rat : ℝ := 420 / 1000000
noncomputable def dS5Rat : ℝ := 100 / 1000000
noncomputable def w0Rat : ℝ := 1 / dS0Rat
noncomputable def w1Rat : ℝ := 1 / dS1Rat
noncomputable def w4Rat : ℝ := 1 / dS4Rat
noncomputable def w5Rat : ℝ := 1 / dS5Rat

theorem r01Param_pos : 0 < r01Param := by
  unfold r01Param cUp1Rat s0Param s1Param
  have h1 : 0 < invSinTet := by linarith [invSinTet_gt]
  have h2 : 0 < 1 / 2 - 2 * alphaTet := by linarith [alphaTet_lt]
  positivity

theorem r01Param_lt : r01Param < (7225 : ℝ) / 10000 := by
  unfold r01Param cUp1Rat s0Param s1Param
  have hden : 0 < (1 / 2 - 2 * alphaTet) * (43 / 500000) := by
    have : 0 < 1 / 2 - 2 * alphaTet := by linarith [alphaTet_lt]
    positivity
  rw [div_lt_iff₀ hden]; nlinarith [invSinTet_lt, alphaTet_lt]

theorem e23Param_gt : (3535 : ℝ) / 1000 < e23Param := by
  unfold e23Param
  rw [lt_div_iff₀ (by linarith [alphaTet_gt])]
  have hprod : (1 + c1Tet * invSinTet) > 1 + (288675 / 1000000) * (1060660 / 1000000) := by
    nlinarith [c1Tet_gt, invSinTet_gt]
  nlinarith [invSinTet_gt, hprod, alphaTet_lt]

theorem e23Param_lt : e23Param < (3536 : ℝ) / 1000 := by
  unfold e23Param
  rw [div_lt_iff₀ (by linarith [alphaTet_gt])]
  have hprod : 1 + c1Tet * invSinTet < 1 + (288676 / 1000000) * (1060661 / 1000000) := by
    nlinarith [c1Tet_gt, c1Tet_lt, invSinTet_gt, invSinTet_lt]
  nlinarith [invSinTet_gt, invSinTet_lt, hprod, alphaTet_gt]

theorem e33Param_gt : (2207 : ℝ) / 100 < e33Param := by
  unfold e33Param
  have hden : 0 < 2 * (3 * alphaTet - 1 / 2) := by linarith [alphaTet_gt]
  rw [lt_div_iff₀ hden]
  have hnum : 1 + 2 * c1Tet * (invSinTet + e23Param) >
      1 + 2 * (288675 / 1000000) * (1060660 / 1000000 + 3535 / 1000) := by
    nlinarith [c1Tet_gt, invSinTet_gt, e23Param_gt]
  nlinarith [invSinTet_gt, hnum, alphaTet_lt]

theorem e33Param_lt : e33Param < (2209 : ℝ) / 100 := by
  unfold e33Param
  have hden : 0 < 2 * (3 * alphaTet - 1 / 2) := by linarith [alphaTet_gt]
  rw [div_lt_iff₀ hden]
  have hnum : 1 + 2 * c1Tet * (invSinTet + e23Param) <
      1 + 2 * (288676 / 1000000) * (1060661 / 1000000 + 3536 / 1000) := by
    nlinarith [c1Tet_gt, c1Tet_lt, invSinTet_gt, invSinTet_lt, e23Param_gt, e23Param_lt]
  nlinarith [invSinTet_gt, invSinTet_lt, hnum, alphaTet_gt]

theorem r04Param_pos : 0 < r04Param := by
  unfold r04Param cUp4Rat s1Param s4Param
  have h1 : 0 < invSinTet + e23Param + e33Param := by linarith [invSinTet_gt, e23Param_gt, e33Param_gt]
  have h2 : 0 < 1 - 4 * alphaTet := by linarith [alphaTet_lt]
  positivity

theorem r04Param_lt : r04Param < (9861 : ℝ) / 10000 := by
  unfold r04Param cUp4Rat s1Param s4Param
  have hden : 0 < (1 - 4 * alphaTet) * (149 / 50000) := by
    have : 0 < 1 - 4 * alphaTet := by linarith [alphaTet_lt]
    positivity
  rw [div_lt_iff₀ hden]; nlinarith [invSinTet_lt, e23Param_lt, e33Param_lt, alphaTet_lt]

theorem e24Param_gt : (2147 : ℝ) / 1000 < e24Param := by
  unfold e24Param
  rw [lt_div_iff₀ (by linarith [alphaTet_gt])]
  have hnum : 3 + 2 * c1Tet * invSinTet > 3 + 2 * (288675 / 1000000) * (1060660 / 1000000) := by
    nlinarith [c1Tet_gt, invSinTet_gt]
  nlinarith [invSinTet_gt, hnum, alphaTet_lt]

theorem e24Param_lt : e24Param < (2149 : ℝ) / 1000 := by
  unfold e24Param
  rw [div_lt_iff₀ (by linarith [alphaTet_gt])]
  have hnum : 3 + 2 * c1Tet * invSinTet < 3 + 2 * (288676 / 1000000) * (1060661 / 1000000) := by
    nlinarith [c1Tet_gt, c1Tet_lt, invSinTet_gt, invSinTet_lt]
  nlinarith [invSinTet_gt, invSinTet_lt, hnum, alphaTet_gt]

theorem e34Param_gt : (3475 : ℝ) / 1000 < e34Param := by
  unfold e34Param
  rw [lt_div_iff₀ (by linarith [alphaTet_gt])]
  have hnum : 2 + 2 * c1Tet * (invSinTet + e24Param) >
      2 + 2 * (288675 / 1000000) * (1060660 / 1000000 + 2147 / 1000) := by
    nlinarith [c1Tet_gt, invSinTet_gt, e24Param_gt]
  nlinarith [invSinTet_gt, hnum, alphaTet_lt]

theorem e34Param_lt : e34Param < (3477 : ℝ) / 1000 := by
  unfold e34Param
  rw [div_lt_iff₀ (by linarith [alphaTet_gt])]
  have hnum : 2 + 2 * c1Tet * (invSinTet + e24Param) <
      2 + 2 * (288676 / 1000000) * (1060661 / 1000000 + 2149 / 1000) := by
    nlinarith [c1Tet_gt, c1Tet_lt, invSinTet_gt, invSinTet_lt, e24Param_gt, e24Param_lt]
  nlinarith [invSinTet_gt, invSinTet_lt, hnum, alphaTet_gt]

theorem e44Param_gt : (9082 : ℝ) / 1000 < e44Param := by
  unfold e44Param
  have hden : 0 < 2 * (4 * alphaTet - 1 / 2) := by linarith [alphaTet_gt]
  rw [lt_div_iff₀ hden]
  have hnum : 1 + 2 * c1Tet * (invSinTet + e24Param + e34Param) >
      1 + 2 * (288675 / 1000000) * (1060660 / 1000000 + 2147 / 1000 + 3475 / 1000) := by
    nlinarith [c1Tet_gt, invSinTet_gt, e24Param_gt, e34Param_gt]
  nlinarith [invSinTet_gt, hnum, alphaTet_lt]

theorem e44Param_lt : e44Param < (9089 : ℝ) / 1000 := by
  unfold e44Param
  have hden : 0 < 2 * (4 * alphaTet - 1 / 2) := by linarith [alphaTet_gt]
  rw [div_lt_iff₀ hden]
  have hnum : 1 + 2 * c1Tet * (invSinTet + e24Param + e34Param) <
      1 + 2 * (288676 / 1000000) * (1060661 / 1000000 + 2149 / 1000 + 3477 / 1000) := by
    nlinarith [c1Tet_gt, c1Tet_lt, invSinTet_gt, invSinTet_lt, e24Param_gt, e24Param_lt, e34Param_gt, e34Param_lt]
  nlinarith [invSinTet_gt, invSinTet_lt, hnum, alphaTet_gt]

theorem r05Param_pos : 0 < r05Param := by
  unfold r05Param cUp5Rat s4Param s5Param
  have h1 : 0 < invSinTet + e24Param + e34Param + e44Param := by
    linarith [invSinTet_gt, e24Param_gt, e34Param_gt, e44Param_gt]
  have h2 : 0 < 1 - 5 * alphaTet := by linarith [alphaTet_lt]
  positivity

theorem r05Param_lt : r05Param < (9738 : ℝ) / 10000 := by
  unfold r05Param cUp5Rat s4Param s5Param
  have hden : 0 < (1 - 5 * alphaTet) * (1191 / 2000) := by
    have : 0 < 1 - 5 * alphaTet := by linarith [alphaTet_lt]
    positivity
  rw [div_lt_iff₀ hden]; nlinarith [invSinTet_lt, e24Param_lt, e34Param_lt, e44Param_lt, alphaTet_lt]

theorem fCC_r01_gt : (8395 : ℝ) / 100000 < fCC r01Param := by
  have hanti : fCC (7225 / 10000 : ℝ) ≤ fCC r01Param :=
    fCC_antitone ⟨r01Param_pos.le, by linarith [r01Param_lt]⟩ ⟨by norm_num, by norm_num⟩ r01Param_lt.le
  have hy : (7633 : ℝ) / 10000 < Real.arccos (7225 / 10000 : ℝ) := by
    apply arccos_gt_of_cos_gt (by norm_num) (by linarith [pi_gt_rat]) (by norm_num)
    have h1 := cos_ge_t6 (x := (7633 : ℝ) / 10000) (by norm_num)
    have h2 : (7225 / 10000 : ℝ) < 1 - ((7633 : ℝ) / 10000) ^ 2 / 2 +
        ((7633 : ℝ) / 10000) ^ 4 / 24 - ((7633 : ℝ) / 10000) ^ 6 / 720 := by norm_num
    linarith
  have hsq : Real.sqrt (1 - (7225 / 10000 : ℝ) ^ 2) < (69138 : ℝ) / 100000 := by
    have h : Real.sqrt (1 - (7225 / 10000 : ℝ) ^ 2) ^ 2 < ((69138 : ℝ) / 100000) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - (7225 / 10000 : ℝ) ^ 2)]
  have hf : (8395 : ℝ) / 100000 < fCC (7225 / 10000 : ℝ) := by
    unfold fCC; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [hy, hsq, pi_lt_rat]
  linarith

theorem fCC_r04_gt : (980 : ℝ) / 1000000 < fCC r04Param := by
  have hanti : fCC (9861 / 10000 : ℝ) ≤ fCC r04Param :=
    fCC_antitone ⟨r04Param_pos.le, by linarith [r04Param_lt]⟩ ⟨by norm_num, by norm_num⟩ r04Param_lt.le
  have hy : (166926 : ℝ) / 1000000 < Real.arccos (9861 / 10000 : ℝ) := by
    apply arccos_gt_of_cos_gt (by norm_num) (by linarith [pi_gt_rat]) (by norm_num)
    have h1 := cos_ge_t6 (x := (166926 : ℝ) / 1000000) (by norm_num)
    have h2 : (9861 / 10000 : ℝ) < 1 - ((166926 : ℝ) / 1000000) ^ 2 / 2 +
        ((166926 : ℝ) / 1000000) ^ 4 / 24 - ((166926 : ℝ) / 1000000) ^ 6 / 720 := by norm_num
    linarith
  have hsq : Real.sqrt (1 - (9861 / 10000 : ℝ) ^ 2) < (166154 : ℝ) / 1000000 := by
    have h : Real.sqrt (1 - (9861 / 10000 : ℝ) ^ 2) ^ 2 < ((166154 : ℝ) / 1000000) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - (9861 / 10000 : ℝ) ^ 2)]
  have hf : (980 : ℝ) / 1000000 < fCC (9861 / 10000 : ℝ) := by
    unfold fCC; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [hy, hsq, pi_lt_rat]
  linarith

theorem fCC_r05_gt : (2530 : ℝ) / 1000000 < fCC r05Param := by
  have hanti : fCC (9738 / 10000 : ℝ) ≤ fCC r05Param :=
    fCC_antitone ⟨r05Param_pos.le, by linarith [r05Param_lt]⟩ ⟨by norm_num, by norm_num⟩ r05Param_lt.le
  have hy : (22941 : ℝ) / 100000 < Real.arccos (9738 / 10000 : ℝ) := by
    apply arccos_gt_of_cos_gt (by norm_num) (by linarith [pi_gt_rat]) (by norm_num)
    have h1 := cos_ge_t6 (x := (22941 : ℝ) / 100000) (by norm_num)
    have h2 : (9738 / 10000 : ℝ) < 1 - ((22941 : ℝ) / 100000) ^ 2 / 2 +
        ((22941 : ℝ) / 100000) ^ 4 / 24 - ((22941 : ℝ) / 100000) ^ 6 / 720 := by norm_num
    linarith
  have hsq : Real.sqrt (1 - (9738 / 10000 : ℝ) ^ 2) < (22741 : ℝ) / 100000 := by
    have h : Real.sqrt (1 - (9738 / 10000 : ℝ) ^ 2) ^ 2 < ((22741 : ℝ) / 100000) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - (9738 / 10000 : ℝ) ^ 2)]
  have hf : (2530 : ℝ) / 1000000 < fCC (9738 / 10000 : ℝ) := by
    unfold fCC; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [hy, hsq, pi_lt_rat]
  linarith

theorem dS0Rat_le_2cap : dS0Rat ≤ 1 / 2 - alphaTet - fCC (1 / √3) := by
  unfold dS0Rat; linarith [alphaTet_lt, fCC_inv_sqrt_three_lt]

theorem dS0Rat_le_m01 : dS0Rat ≤ 1 / 2 - alphaTet := by
  unfold dS0Rat; linarith [alphaTet_lt]

theorem dS1Rat_le_infcap : dS1Rat ≤ (1 / 2 - alphaTet) * (1 - rStarTet) := by
  unfold dS1Rat; nlinarith [alphaTet_lt, rStarTet_lt]

theorem dS1Rat_le_m2b : dS1Rat ≤ (1 / 2 - 2 * alphaTet) * (2 * fCC r01Param) := by
  unfold dS1Rat; nlinarith [alphaTet_lt, fCC_r01_gt]

theorem dS4Rat_le_infcap : dS4Rat ≤ (1 / 2 - alphaTet) * (1 - rStarTet) := by
  unfold dS4Rat; nlinarith [alphaTet_lt, rStarTet_lt]

theorem dS4Rat_le_m3d : dS4Rat ≤ (1 - 4 * alphaTet) * (2 * fCC r04Param) := by
  unfold dS4Rat; nlinarith [alphaTet_lt, fCC_r04_gt]

theorem dS5Rat_le_m4e : dS5Rat ≤ (1 - 5 * alphaTet) * (2 * fCC r05Param) := by
  unfold dS5Rat; nlinarith [alphaTet_lt, fCC_r05_gt]

noncomputable def bCert : ℝ :=
  (π * (617055 : ℝ) / 100000 * rLocParam ^ 2) /
    ((8 / 3 : ℝ) * (w0Rat * 5 / s0Param ^ 2 + w1Rat * 5 / s1Param ^ 2 +
      w4Rat * 5 / s4Param ^ 2 + w5Rat * 41 / s5Param ^ 2))

theorem bCert_gt : (41 : ℝ) / 1000000000000000 < bCert := by
  unfold bCert rLocParam w0Rat w1Rat w4Rat w5Rat dS0Rat dS1Rat dS4Rat dS5Rat
    s0Param s1Param s4Param s5Param
  have hden : (0 : ℝ) < (8 / 3) * (1 / (150000 / 1000000) * 5 / (3 / 125000) ^ 2 +
      1 / (18000 / 1000000) * 5 / (43 / 500000) ^ 2 +
      1 / (420 / 1000000) * 5 / (149 / 50000) ^ 2 +
      1 / (100 / 1000000) * 41 / (1191 / 2000) ^ 2) := by norm_num
  rw [lt_div_iff₀ hden]
  nlinarith [pi_gt_rat]

theorem one_div_one_add_bCert_le : 1 / (1 + bCert) ≤ (24999999999999 : ℝ) / 25000000000000 := by
  have hb := bCert_gt
  have hpos : 0 < 1 + bCert := by linarith
  rw [div_le_iff₀ hpos]
  linarith

end TetrahedronPacking
