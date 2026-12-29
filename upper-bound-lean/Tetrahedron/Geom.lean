module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.WedgeBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Basic


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory
open scoped ENNReal BigOperators


lemma forall_fin4_iff (P : Fin 4 → Prop) :
    (∀ f : Fin 4, P f) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ f => by fin_cases f <;> assumption⟩

lemma mem_Ktet_iff (x : E) :
    x ∈ Ktet ↔ ∀ f : Fin 4, tetFaceVal f x ≤ 1 := by
  rw [forall_fin4_iff]
  simp only [Ktet, Set.mem_ofPred_eq, tetFaceVal]

lemma tetFaceVal_eq_inner (f : Fin 4) (x : E) :
    tetFaceVal f x = √3 * inner ℝ x (tetFaceNormal f) := by
  have hs3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [inner_E_eq]
  fin_cases f <;> simp only [tetFaceVal, tetFaceNormal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [hs3] <;> ring

lemma tetFaceNormal_norm (f : Fin 4) : ‖tetFaceNormal f‖ = 1 := by
  have hsq : ‖tetFaceNormal f‖ ^ 2 = 1 := by
    rw [norm_sq_E_eq]
    fin_cases f <;> simp only [tetFaceNormal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  nlinarith [norm_nonneg (tetFaceNormal f)]

lemma tetFaceNormal_inner_ne {f1 f2 : Fin 4} (hne : f1 ≠ f2) :
    inner ℝ (tetFaceNormal f1) (tetFaceNormal f2) = -Real.cos thetaTet := by
  rw [cos_thetaTet, inner_E_eq]
  have hs3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases f1 <;> fin_cases f2
  all_goals first
    | exact (hne rfl).elim
    | (simp only [tetFaceNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
       field_simp [hs3]; nlinarith [hsq])

lemma tetVert_mem_Ktet (i : Fin 4) : tetVert i ∈ Ktet := by
  fin_cases i <;> simp [Ktet, tetVert] <;> norm_num

lemma Ktet_closed : IsClosed Ktet := by
  have hc0 : Continuous (fun x : E => -x 0 - x 1 - x 2) :=
    ((PiLp.continuous_apply 2 _ 0).neg.sub (PiLp.continuous_apply 2 _ 1)).sub (PiLp.continuous_apply 2 _ 2)
  have hc1 : Continuous (fun x : E => -x 0 + x 1 + x 2) :=
    ((PiLp.continuous_apply 2 _ 0).neg.add (PiLp.continuous_apply 2 _ 1)).add (PiLp.continuous_apply 2 _ 2)
  have hc2 : Continuous (fun x : E => x 0 - x 1 + x 2) :=
    ((PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)).add (PiLp.continuous_apply 2 _ 2)
  have hc3 : Continuous (fun x : E => x 0 + x 1 - x 2) :=
    ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).sub (PiLp.continuous_apply 2 _ 2)
  exact (isClosed_le hc0 continuous_const).inter
    ((isClosed_le hc1 continuous_const).inter
      ((isClosed_le hc2 continuous_const).inter (isClosed_le hc3 continuous_const)))

lemma Ktet_measurable : MeasurableSet Ktet := Ktet_closed.measurableSet

lemma Ktet_convex : Convex ℝ Ktet := by
  intro x hx y hy a b ha hb hab
  simp only [mem_Ktet_iff] at hx hy ⊢
  intro f
  have hlin : tetFaceVal f (a • x + b • y) = a * tetFaceVal f x + b * tetFaceVal f y := by
    fin_cases f <;> simp only [tetFaceVal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hlin]; nlinarith [hx f, hy f]

lemma Ktet_coords_le_one {x : E} (hx : x ∈ Ktet) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma Ktet_subset_closedBall_sqrt3 : Ktet ⊆ Metric.closedBall (0 : E) √3 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases Ktet_coords_le_one hx with ⟨h0, h1, h2⟩
  have hsq : ‖x‖ ^ 2 ≤ (√3) ^ 2 := by
    rw [norm_sq_E_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), abs_le.mp h0, abs_le.mp h1, abs_le.mp h2]
  nlinarith [norm_nonneg x, Real.sqrt_nonneg 3]

lemma interior_Ktet_eq :
    interior Ktet = { x : E | ∀ f : Fin 4, tetFaceVal f x < 1 } := by
  set U : Set E := { x : E | ∀ f : Fin 4, tetFaceVal f x < 1 }
  have hU_open : IsOpen U := by
    have hcont : ∀ f : Fin 4, Continuous (tetFaceVal f) := fun f => by
      fin_cases f
      · exact ((PiLp.continuous_apply 2 _ 0).neg.sub (PiLp.continuous_apply 2 _ 1)).sub (PiLp.continuous_apply 2 _ 2)
      · exact ((PiLp.continuous_apply 2 _ 0).neg.add (PiLp.continuous_apply 2 _ 1)).add (PiLp.continuous_apply 2 _ 2)
      · exact ((PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)).add (PiLp.continuous_apply 2 _ 2)
      · exact ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).sub (PiLp.continuous_apply 2 _ 2)
    have hEq : U = ⋂ f : Fin 4, { x : E | tetFaceVal f x < 1 } := by ext x; simp [U]
    rw [hEq]; exact isOpen_iInter_of_finite (fun f => isOpen_lt (hcont f) continuous_const)
  have hU_sub : U ⊆ Ktet := fun x hx => (mem_Ktet_iff x).mpr (fun f => (hx f).le)
  apply Set.Subset.antisymm
  · intro x hx
    rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
    intro f
    have hpt : x + (ε / 2) • tetFaceNormal f ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), tetFaceNormal_norm, mul_one]; linarith
    have hm : tetFaceVal f (x + (ε / 2) • tetFaceNormal f) ≤ 1 :=
      (mem_Ktet_iff _).mp (interior_subset (hball hpt)) f
    rw [tetFaceVal_eq_inner, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      tetFaceNormal_norm] at hm
    rw [tetFaceVal_eq_inner]
    simp only [conj_trivial, one_pow, mul_one] at hm
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · exact interior_maximal hU_sub hU_open

lemma ball_inv_sqrt_three_subset_interior_Ktet :
    Metric.ball (0 : E) (1 / √3) ⊆ interior Ktet := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [interior_Ktet_eq]
  intro f
  rw [tetFaceVal_eq_inner]
  have hcs := (abs_le.mp (abs_real_inner_le_norm x (tetFaceNormal f))).2
  rw [tetFaceNormal_norm, mul_one] at hcs
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : √3 * (1 / √3) = 1 := by field_simp [hs3.ne']
  nlinarith

private lemma integral_abs_sub_Icc {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ x in (-1 : ℝ)..1, |x - c| = 1 + c ^ 2 := by
  have hcont : Continuous (fun x : ℝ => |x - c|) := continuous_abs.comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) c) (hcont.intervalIntegrable c 1)]
  have h1 : ∫ x in (-1 : ℝ)..c, |x - c| = ∫ x in (-1 : ℝ)..c, (c - x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hc.1] at hx; rw [abs_of_nonpos (by linarith [hx.2])]; ring
  have h2 : ∫ x in c..1, |x - c| = ∫ x in c..1, (x - c) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hc.2] at hx; rw [abs_of_nonneg (by linarith [hx.1])]
  have hid1 : IntervalIntegrable (fun x : ℝ => x) volume (-1) c :=
    continuous_id.intervalIntegrable _ _
  have hid2 : IntervalIntegrable (fun x : ℝ => x) volume c 1 :=
    continuous_id.intervalIntegrable _ _
  rw [h1, h2,
    intervalIntegral.integral_sub intervalIntegrable_const hid1,
    intervalIntegral.integral_sub hid2 intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma volume_tet_slice_2d {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (∫⁻ q : ℝ × ℝ, Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[q.1, q.2, z]) =
      ENNReal.ofReal (2 - 2 * z ^ 2) := by
  have hmS : Measurable (fun q : ℝ × ℝ => Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[q.1, q.2, z]) :=
    (measurable_const.indicator Ktet_measurable).comp
      (equivEProd.symm.measurable.comp (measurable_id.prodMk measurable_const))
  rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hmS.aemeasurable]
  have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[x, y, z]) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x => ENNReal.ofReal (2 - |x - z| - |x + z|)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      set lo : ℝ := -1 + |x + z|
      set hi : ℝ := 1 - |x - z|
      have hlo_hi : lo ≤ hi := by
        dsimp only [lo, hi]
        have h1 : |x + z| ≤ 2 - |x - z| := by
          rcases le_or_gt 0 (x + z) with hxz | hxz <;> rcases le_or_gt 0 (x - z) with hmx | hmx
          · rw [abs_of_nonneg hxz, abs_of_nonneg hmx]; linarith [hx.2]
          · rw [abs_of_nonneg hxz, abs_of_neg hmx]; linarith [hz.2]
          · rw [abs_of_neg hxz, abs_of_nonneg hmx]; linarith [hz.1]
          · rw [abs_of_neg hxz, abs_of_neg hmx]; linarith [hx.1]
        linarith
      have heq : (fun y : ℝ => Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[x, y, z]) =
          Set.indicator (Set.Icc lo hi) (fun _ => (1 : ℝ≥0∞)) := by
        ext y
        have hiff : (!₂[x, y, z] : E) ∈ Ktet ↔ y ∈ Set.Icc lo hi := by
          simp only [Ktet, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          dsimp only [lo, hi]
          constructor
          · rintro ⟨h0, h1, h2, h3⟩
            have hxz : |x + z| ≤ 1 + y := abs_le.mpr ⟨by linarith, by linarith⟩
            have hmx : |x - z| ≤ 1 - y := abs_le.mpr ⟨by linarith, by linarith⟩
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨hlo, hhi⟩
            have hxz := abs_le.mp (by linarith : |x + z| ≤ 1 + y)
            have hmx := abs_le.mp (by linarith : |x - z| ≤ 1 - y)
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        by_cases hy : y ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
      congr 1; dsimp only [lo, hi]; ring
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ y : ℝ, Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[x, y, z] = 0 := fun y =>
        Set.indicator_of_notMem (fun hm => hx (by
          have h := (Ktet_coords_le_one hm).1
          simpa using abs_le.mp h)) _
      rw [lintegral_congr h0, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hf_cont : Continuous (fun x : ℝ => 2 - |x - z| - |x + z|) :=
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).sub
      (continuous_abs.comp (continuous_id.add continuous_const))
  have hint : IntegrableOn (fun x : ℝ => 2 - |x - z| - |x + z|) (Set.Ioc (-1 : ℝ) 1) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] (fun x : ℝ => 2 - |x - z| - |x + z|) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => by
      change 0 ≤ 2 - |x - z| - |x + z|
      rcases le_or_gt 0 (x + z) with hxz | hxz <;> rcases le_or_gt 0 (x - z) with hmx | hmx
      · rw [abs_of_nonneg hxz, abs_of_nonneg hmx]; linarith [hx.2]
      · rw [abs_of_nonneg hxz, abs_of_neg hmx]; linarith [hz.2]
      · rw [abs_of_neg hxz, abs_of_nonneg hmx]; linarith [hz.1]
      · rw [abs_of_neg hxz, abs_of_neg hmx]; linarith [hx.1.le])
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  have h1 : IntervalIntegrable (fun x : ℝ => |x - z|) volume (-1) 1 :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => |x + z|) volume (-1) 1 :=
    (continuous_abs.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub h1) h2,
    intervalIntegral.integral_sub intervalIntegrable_const h1,
    intervalIntegral.integral_const, smul_eq_mul,
    integral_abs_sub_Icc hz,
    show (∫ x in (-1 : ℝ)..1, |x + z|) = ∫ x in (-1 : ℝ)..1, |x - (-z)| by
      refine intervalIntegral.integral_congr fun x _ => ?_; rw [sub_neg_eq_add],
    integral_abs_sub_Icc ⟨by linarith [hz.2], by linarith [hz.1]⟩]
  ring

theorem volume_Ktet_eq : volume Ktet = ENNReal.ofReal (8 / 3) := by
  rw [← lintegral_indicator_one Ktet_measurable, lintegral_E_eq_prod]
  change ∫⁻ p : (ℝ × ℝ) × ℝ,
      Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[p.1.1, p.1.2, p.2] = ENNReal.ofReal (8 / 3)
  have hmP : Measurable (fun p : (ℝ × ℝ) × ℝ => Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[p.1.1, p.1.2, p.2]) :=
    (measurable_const.indicator Ktet_measurable).comp equivEProd.symm.measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmP.aemeasurable]
  have hslice : ∀ z : ℝ,
      (∫⁻ q : ℝ × ℝ, Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[q.1, q.2, z]) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun z => ENNReal.ofReal (2 - 2 * z ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hz, volume_tet_slice_2d hz]
    · rw [Set.indicator_of_notMem hz]
      have h0 : ∀ q : ℝ × ℝ, Set.indicator Ktet (fun _ => (1 : ℝ≥0∞)) !₂[q.1, q.2, z] = 0 := fun q =>
        Set.indicator_of_notMem (fun hm => hz (by
          have h := (Ktet_coords_le_one hm).2.2
          simpa using abs_le.mp h)) _
      rw [lintegral_congr h0, lintegral_zero]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hint : IntegrableOn (fun z : ℝ => 2 - 2 * z ^ 2) (Set.Ioc (-1 : ℝ) 1) volume :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] (fun z : ℝ => 2 - 2 * z ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun z hz => by
      change 0 ≤ 2 - 2 * z ^ 2; nlinarith [hz.1, hz.2])
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  have hpow : IntervalIntegrable (fun z : ℝ => 2 * z ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hpow,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  norm_num


noncomputable def mkSignedPerm (s0 s1 s2 : ℝ) (h0 : s0 ^ 2 = 1) (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1)
    (σ : Equiv.Perm (Fin 3)) : E ≃ₗᵢ[ℝ] E :=
  let s : Fin 3 → ℝ := ![s0, s1, s2]
  have hs : ∀ i : Fin 3, (s i) ^ 2 = 1 := fun i => by fin_cases i <;> assumption
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 => s i * x (σ i))
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  let g : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 => s (σ.symm i) * x (σ.symm i))
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap f g
    (by ext x i; simp [f, g, ← mul_assoc, ← sq, hs])
    (by ext x i; simp [f, g, ← mul_assoc, ← sq, hs])
  { toLinearEquiv := e
    norm_map' := fun x => by
      have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_E_eq, norm_sq_E_eq]
        have hsum : ∑ i : Fin 3, (e x i) ^ 2 = ∑ i : Fin 3, (x (σ i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change (s i * x (σ i)) ^ 2 = (x (σ i)) ^ 2
          rw [mul_pow, hs i, one_mul]
        have hperm : ∑ i : Fin 3, (x (σ i)) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 :=
          Equiv.sum_comp σ (fun i => (x i) ^ 2)
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum hperm
        linarith
      nlinarith [norm_nonneg (e x), norm_nonneg x] }

lemma mkSignedPerm_apply (s0 s1 s2 : ℝ) (h0 : s0 ^ 2 = 1) (h1 : s1 ^ 2 = 1) (h2 : s2 ^ 2 = 1)
    (σ : Equiv.Perm (Fin 3)) (x : E) :
    (mkSignedPerm s0 s1 s2 h0 h1 h2 σ x) 0 = s0 * x (σ 0) ∧
    (mkSignedPerm s0 s1 s2 h0 h1 h2 σ x) 1 = s1 * x (σ 1) ∧
    (mkSignedPerm s0 s1 s2 h0 h1 h2 σ x) 2 = s2 * x (σ 2) :=
  ⟨rfl, rfl, rfl⟩

def tetVertSet : Set E := Set.range tetVert

lemma tetVert_injective : Function.Injective tetVert := by
  intro a b hab
  have h0 := congr_arg (fun v : E => v 0) hab
  have h1 := congr_arg (fun v : E => v 1) hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (exfalso; simp [tetVert] at h0; linarith)
    | (exfalso; simp [tetVert] at h1; linarith)

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
    σ = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
    σ = (Equiv.swap 1 2).trans (Equiv.swap 0 1) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a at h01 h02
  generalize h1 : σ 1 = b at h01 h12
  generalize h2 : σ 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try exact (h01 rfl).elim) <;> (try exact (h02 rfl).elim) <;> (try exact (h12 rfl).elim)
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]))))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def])))))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def])))

lemma td_preserves_Ktet_and_verts {s0 s1 s2 : ℝ} (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (hprod : s0 * s1 * s2 = 1)
    (σ : Equiv.Perm (Fin 3)) :
    let Q := mkSignedPerm s0 s1 s2 (by rcases h0 with rfl | rfl <;> norm_num)
      (by rcases h1 with rfl | rfl <;> norm_num)
      (by rcases h2 with rfl | rfl <;> norm_num) σ
    (∀ y, Q y ∈ Ktet ↔ y ∈ Ktet) ∧ (∀ y, Q y ∈ tetVertSet ↔ y ∈ tetVertSet) := by
  intro Q
  have hK : ∀ y, Q y ∈ Ktet ↔ y ∈ Ktet := by
    intro y
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first
      | (exfalso; linarith)
      | (rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
           (simp only [Q, Ktet, Set.mem_ofPred_eq, mkSignedPerm_apply,
              Equiv.Perm.one_apply, Equiv.trans_apply, Equiv.swap_apply_def,
              one_mul, neg_one_mul, Fin.reduceEq, ite_true, ite_false]) <;>
           (constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
  have hV : ∀ y, Q y ∈ tetVertSet ↔ y ∈ tetVertSet := by
    have himg : ∀ i : Fin 4, Q (tetVert i) ∈ tetVertSet := by
      intro i
      let v : E := Q (tetVert i)
      have hcoord : ∀ j : Fin 3, (tetVert i) j = 1 ∨ (tetVert i) j = -1 := fun j => by
        fin_cases i <;> fin_cases j <;> simp [tetVert]
      have hs_val : ∀ j : Fin 3, (![s0, s1, s2] : Fin 3 → ℝ) j = 1 ∨ (![s0, s1, s2] : Fin 3 → ℝ) j = -1 := fun j => by
        fin_cases j <;> assumption
      have hv_pm : ∀ j : Fin 3, v j = 1 ∨ v j = -1 := fun j => by
        change (![s0, s1, s2] : Fin 3 → ℝ) j * (tetVert i) (σ j) = 1 ∨
          (![s0, s1, s2] : Fin 3 → ℝ) j * (tetVert i) (σ j) = -1
        rcases hs_val j with ha | ha <;> rcases hcoord (σ j) with hb | hb <;> simp [ha, hb]
      have hv_prod : v 0 * v 1 * v 2 = 1 := by
        have h1' : v 0 * v 1 * v 2 = (s0 * s1 * s2) * ((tetVert i) (σ 0) * (tetVert i) (σ 1) * (tetVert i) (σ 2)) := by
          change (s0 * (tetVert i) (σ 0)) * (s1 * (tetVert i) (σ 1)) * (s2 * (tetVert i) (σ 2)) = _; ring
        have h2' : (tetVert i) (σ 0) * (tetVert i) (σ 1) * (tetVert i) (σ 2) =
            (tetVert i) 0 * (tetVert i) 1 * (tetVert i) 2 := by
          have hp := Equiv.prod_comp σ (fun j : Fin 3 => (tetVert i) j)
          rw [Fin.prod_univ_three, Fin.prod_univ_three] at hp; exact hp
        have h3' : (tetVert i) 0 * (tetVert i) 1 * (tetVert i) 2 = 1 := by
          fin_cases i <;> simp [tetVert]
        rw [h1', hprod, one_mul, h2', h3']
      rcases hv_pm 0 with c0 | c0 <;> rcases hv_pm 1 with c1 | c1 <;> rcases hv_pm 2 with c2 | c2
      · exact ⟨0, by change tetVert 0 = v; ext j; fin_cases j <;> simp [tetVert, c0, c1, c2]⟩
      · exfalso; rw [c0, c1, c2] at hv_prod; norm_num at hv_prod
      · exfalso; rw [c0, c1, c2] at hv_prod; norm_num at hv_prod
      · exact ⟨1, by change tetVert 1 = v; ext j; fin_cases j <;> simp [tetVert, c0, c1, c2]⟩
      · exfalso; rw [c0, c1, c2] at hv_prod; norm_num at hv_prod
      · exact ⟨2, by change tetVert 2 = v; ext j; fin_cases j <;> simp [tetVert, c0, c1, c2]⟩
      · exact ⟨3, by change tetVert 3 = v; ext j; fin_cases j <;> simp [tetVert, c0, c1, c2]⟩
      · exfalso; rw [c0, c1, c2] at hv_prod; norm_num at hv_prod
    intro y; constructor
    · intro hy
      have hQinv : ∀ i : Fin 4, ∃ j : Fin 4, Q (tetVert j) = tetVert i := by
        intro i
        have hfin : (Finset.univ.image (fun j : Fin 4 => Q (tetVert j))) ⊆
            Finset.univ.image tetVert := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
          rcases himg j with ⟨k, hk⟩; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
        have hinj : Function.Injective (fun j : Fin 4 => Q (tetVert j)) := Q.injective.comp tetVert_injective
        have hcard : (Finset.univ.image (fun j : Fin 4 => Q (tetVert j))).card =
            (Finset.univ.image tetVert).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ tetVert_injective]
        have heq := Finset.eq_of_subset_of_card_le hfin (le_of_eq hcard.symm)
        have hmem : tetVert i ∈ Finset.univ.image (fun j : Fin 4 => Q (tetVert j)) := by
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      rcases hy with ⟨i, hi⟩
      rcases hQinv i with ⟨j, hj⟩
      exact ⟨j, Q.injective (hj.trans hi)⟩
    · rintro ⟨i, rfl⟩; exact himg i
  exact ⟨hK, hV⟩

theorem exists_td_map_vert_to_zero (i : Fin 4) :
    ∃ Q : E ≃ₗᵢ[ℝ] E,
      (∀ y, Q y ∈ Ktet ↔ y ∈ Ktet) ∧
      (∀ y, Q y ∈ tetVertSet ↔ y ∈ tetVertSet) ∧
      Q (tetVert i) = !₂[1, 1, 1] := by
  fin_cases i
  · exact ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetVert, mkSignedPerm_apply]⟩
  · exact ⟨mkSignedPerm 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetVert, mkSignedPerm_apply]⟩
  · exact ⟨mkSignedPerm (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetVert, mkSignedPerm_apply]⟩
  · exact ⟨mkSignedPerm (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetVert, mkSignedPerm_apply]⟩

theorem exists_td_map_edge_to_zero (k : Fin 6) :
    ∃ Q : E ≃ₗᵢ[ℝ] E,
      (∀ y, Q y ∈ Ktet ↔ y ∈ Ktet) ∧
      (∀ y, Q y ∈ tetVertSet ↔ y ∈ tetVertSet) ∧
      Q (tetVert (tetEdge k).1) = !₂[1, 1, 1] ∧
      Q (tetVert (tetEdge k).2) = !₂[1, -1, -1] := by
  fin_cases k
  · exact ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply]⟩
  · exact ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 1),
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 1)).1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 1)).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def]⟩
  · exact ⟨mkSignedPerm 1 1 1 (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 2),
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 2)).1,
      (td_preserves_Ktet_and_verts (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 2)).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def]⟩
  · exact ⟨mkSignedPerm (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 2),
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 2)).1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) (Equiv.swap 0 2)).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def]⟩
  · exact ⟨mkSignedPerm (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (Equiv.swap 0 1),
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) (Equiv.swap 0 1)).1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) (Equiv.swap 0 1)).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply, Equiv.swap_apply_def]⟩
  · exact ⟨mkSignedPerm (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) 1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) 1).1,
      (td_preserves_Ktet_and_verts (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) 1).2,
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply],
      by ext j; fin_cases j <;> simp [tetEdge, tetVert, mkSignedPerm_apply]⟩

theorem exists_s3_sorted_perm (x : E) :
    ∃ σ : Equiv.Perm (Fin 3), x (σ 2) ≤ x (σ 1) ∧ x (σ 1) ≤ x (σ 0) := by
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
    · rcases le_total (x 0) (x 2) with h02 | h20
      · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
      · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
  · rcases le_total (x 0) (x 2) with h02 | h20
    · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
    · rcases le_total (x 1) (x 2) with h12 | h21
      · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_def]; linarith, by simp [Equiv.swap_apply_def]; linarith⟩
      · exact ⟨1, by simp; linarith, by simp; linarith⟩


lemma tetEdge_len (k : Fin 6) : ‖tetVert (tetEdge k).2 - tetVert (tetEdge k).1‖ = 2 * √2 := by
  have hsq : ‖tetVert (tetEdge k).2 - tetVert (tetEdge k).1‖ ^ 2 = (2 * √2) ^ 2 := by
    rw [norm_sq_E_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases k <;> simp [tetEdge, tetVert] <;> norm_num
  nlinarith [norm_nonneg (tetVert (tetEdge k).2 - tetVert (tetEdge k).1), Real.sqrt_nonneg 2]

theorem tetEdge_self_dist_ge {k1 k2 : Fin 6} (hne : k1 ≠ k2) {t1 t2 : ℝ}
    (ht1 : t1 ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam))
    (ht2 : t2 ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam)) :
    tTrimParam ≤ ‖tetEdgePt k1 t1 - tetEdgePt k2 t2‖ := by
  rcases exists_td_map_edge_to_zero k1 with ⟨Q, _, hQV, hQ1, hQ2⟩
  rw [← Q.norm_map, map_sub]
  set u : ℝ := t1 / (2 * √2)
  set v : ℝ := t2 / (2 * √2)
  have hp1 : Q (tetEdgePt k1 t1) = !₂[1, 1 - 2 * u, 1 - 2 * u] := by
    unfold tetEdgePt; rw [map_add, map_smul, map_sub, hQ1, hQ2]
    ext i; fin_cases i <;> simp [u] <;> ring
  set A : E := Q (tetVert (tetEdge k2).1)
  set B : E := Q (tetVert (tetEdge k2).2)
  have hA_mem : A ∈ tetVertSet := (hQV _).mpr ⟨(tetEdge k2).1, rfl⟩
  have hB_mem : B ∈ tetVertSet := (hQV _).mpr ⟨(tetEdge k2).2, rfl⟩
  have hAB_ne_eq : A ≠ B := fun h => by
    have h1 := tetVert_injective (Q.injective h)
    fin_cases k2 <;> simp [tetEdge] at h1
  have hAB_not01 : ¬ ((A = !₂[1, 1, 1] ∧ B = !₂[1, -1, -1]) ∨
      (A = !₂[1, -1, -1] ∧ B = !₂[1, 1, 1])) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have ha : (tetEdge k2).1 = (tetEdge k1).1 := tetVert_injective (Q.injective (h1.trans hQ1.symm))
      have hb : (tetEdge k2).2 = (tetEdge k1).2 := tetVert_injective (Q.injective (h2.trans hQ2.symm))
      fin_cases k1 <;> fin_cases k2 <;> simp [tetEdge] at ha hb <;> exact hne rfl
    · have ha : (tetEdge k2).1 = (tetEdge k1).2 := tetVert_injective (Q.injective (h1.trans hQ2.symm))
      have hb : (tetEdge k2).2 = (tetEdge k1).1 := tetVert_injective (Q.injective (h2.trans hQ1.symm))
      fin_cases k1 <;> fin_cases k2 <;> simp [tetEdge] at ha hb
  have hp2 : Q (tetEdgePt k2 t2) = (1 - v) • A + v • B := by
    unfold tetEdgePt; rw [map_add, map_smul, map_sub]
    ext i; simp only [A, B, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hp1, hp2]
  have hs2_pos : 0 < 2 * √2 := by positivity
  have hu_lo : tTrimParam / (2 * √2) ≤ u := div_le_div_of_nonneg_right ht1.1 hs2_pos.le
  have hu_hi : u ≤ 1 - tTrimParam / (2 * √2) := by
    rw [le_sub_iff_add_le, show u + tTrimParam / (2 * √2) = (t1 + tTrimParam) / (2 * √2) by ring,
      div_le_one hs2_pos]; linarith [ht1.2]
  have hv_lo : tTrimParam / (2 * √2) ≤ v := div_le_div_of_nonneg_right ht2.1 hs2_pos.le
  have hv_hi : v ≤ 1 - tTrimParam / (2 * √2) := by
    rw [le_sub_iff_add_le, show v + tTrimParam / (2 * √2) = (t2 + tTrimParam) / (2 * √2) by ring,
      div_le_one hs2_pos]; linarith [ht2.2]
  have hsq_t : (tTrimParam / (2 * √2)) ^ 2 = tTrimParam ^ 2 / 8 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have htt_nn : 0 ≤ tTrimParam / (2 * √2) := div_nonneg (by unfold tTrimParam; norm_num) hs2_pos.le
  have h_u_sq : tTrimParam ^ 2 / 8 ≤ u ^ 2 := by nlinarith only [hu_lo, htt_nn, hsq_t]
  have h_1u_sq : tTrimParam ^ 2 / 8 ≤ (1 - u) ^ 2 := by nlinarith only [hu_hi, htt_nn, hsq_t]
  have h_v_sq : tTrimParam ^ 2 / 8 ≤ v ^ 2 := by nlinarith only [hv_lo, htt_nn, hsq_t]
  have h_1v_sq : tTrimParam ^ 2 / 8 ≤ (1 - v) ^ 2 := by nlinarith only [hv_hi, htt_nn, hsq_t]
  have ht_small : tTrimParam ^ 2 < 1 := by unfold tTrimParam; norm_num
  have hsq_dist : tTrimParam ^ 2 ≤ ‖(!₂[1, 1 - 2 * u, 1 - 2 * u] : E) - ((1 - v) • A + v • B)‖ ^ 2 := by
    rcases hA_mem with ⟨iA, hiA⟩
    rcases hB_mem with ⟨iB, hiB⟩
    rw [← hiA, ← hiB] at hAB_ne_eq hAB_not01 ⊢
    have hne_i : iA ≠ iB := fun h => hAB_ne_eq (congrArg tetVert h)
    have hnot01 : ¬ (iA = 0 ∧ iB = 1) ∧ ¬ (iA = 1 ∧ iB = 0) :=
      ⟨fun ⟨h1, h2⟩ => hAB_not01 (Or.inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩),
       fun ⟨h1, h2⟩ => hAB_not01 (Or.inr ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩)⟩
    have hsq1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (1 - u - v) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (u + v - 1) ^ 2 := sq_nonneg _
    ring_nf at h_1u_sq h_1v_sq hsq1 hsq2 hsq3
    rw [norm_sq_E_eq]
    fin_cases iA <;> fin_cases iB <;>
      first
      | exact (hne_i rfl).elim
      | exact (hnot01.1 ⟨rfl, rfl⟩).elim
      | exact (hnot01.2 ⟨rfl, rfl⟩).elim
      | (simp only [tetVert, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, mul_neg]
         ring_nf
         linarith only [h_u_sq, h_1u_sq, h_v_sq, h_1v_sq, ht_small, hsq1, hsq2, hsq3])
  have htt0 : 0 ≤ tTrimParam := by unfold tTrimParam; norm_num
  nlinarith [norm_nonneg ((!₂[1, 1 - 2 * u, 1 - 2 * u] : E) - ((1 - v) • A + v • B))]


theorem canonical_edge_ball_Ktet_iff {t : ℝ}
    (ht : t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam)) {y : E}
    (hy : y ∈ Metric.ball (tetEdgePt 0 t) ((1 + s5Param) * rLocParam)) :
    (y ∈ Ktet ↔ tetFaceVal 2 y ≤ 1 ∧ tetFaceVal 3 y ≤ 1) ∧
    (y ∈ interior Ktet ↔ tetFaceVal 2 y < 1 ∧ tetFaceVal 3 y < 1) := by
  have hp : tetEdgePt 0 t = !₂[1, 1 - t / √2, 1 - t / √2] := by
    have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    unfold tetEdgePt; ext i; fin_cases i
    · simp [tetEdge, tetVert]
    · simp [tetEdge, tetVert]; field_simp [hs2]; ring
    · simp [tetEdge, tetVert]; field_simp [hs2]; ring
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hface_strict : ∀ f ∈ ({0, 1} : Finset (Fin 4)), tetFaceVal f y < 1 := by
    intro f hf
    have hdiff : tetFaceVal f y - tetFaceVal f (tetEdgePt 0 t) < √3 * ((1 + s5Param) * rLocParam) := by
      have hlin : tetFaceVal f y - tetFaceVal f (tetEdgePt 0 t) =
          √3 * inner ℝ (y - tetEdgePt 0 t) (tetFaceNormal f) := by
        rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
      rw [hlin]
      have hcs := (abs_le.mp (abs_real_inner_le_norm (y - tetEdgePt 0 t) (tetFaceNormal f))).2
      rw [tetFaceNormal_norm, mul_one] at hcs
      have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hR_ub : √3 * ((1 + s5Param) * rLocParam) < 7 / 100 := by
      unfold s5Param rLocParam; nlinarith [sqrt_three_lt]
    have ht_lo : tTrimParam / √2 ≤ t / √2 := div_le_div_of_nonneg_right ht.1 (Real.sqrt_nonneg 2)
    have ht_hi : t / √2 ≤ 2 - tTrimParam / √2 := by
      rw [le_sub_iff_add_le, show t / √2 + tTrimParam / √2 = (t + tTrimParam) / √2 by ring,
        div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith [ht.2]
    have htrim_gt : (11 / 100 : ℝ) < 2 * (tTrimParam / √2) := by
      unfold tTrimParam; rw [mul_div_assoc', lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [sqrt_two_lt]
    rw [hp] at hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simp [tetFaceVal] at hdiff ⊢
      linarith
    · simp [tetFaceVal] at hdiff ⊢
      linarith
  have h0 : tetFaceVal 0 y < 1 := hface_strict 0 (by simp)
  have h1 : tetFaceVal 1 y < 1 := hface_strict 1 (by simp)
  constructor
  · rw [mem_Ktet_iff, forall_fin4_iff]
    exact ⟨fun ⟨_, _, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨h0.le, h1.le, h2, h3⟩⟩
  · rw [interior_Ktet_eq, Set.mem_ofPred_eq, forall_fin4_iff]
    exact ⟨fun ⟨_, _, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨h0, h1, h2, h3⟩⟩


private lemma not_all_three_incident_faces_hit {p : E} {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1 / 10)
    (hp_out : p ∉ interior Ktet)
    (hdist0 : kappaParam * r ≤ ‖p - tetVert 0‖)
    (hhit : (Ktet ∩ Metric.ball p r).Nonempty) :
    ∃ f ∈ ({1, 2, 3} : Finset (Fin 4)), tetFaceVal f p ≤ 1 - √3 * r := by
  by_contra hall
  push Not at hall
  have hf1 : 1 - √3 * r < tetFaceVal 1 p := hall 1 (by simp)
  have hf2 : 1 - √3 * r < tetFaceVal 2 p := hall 2 (by simp)
  have hf3 : 1 - √3 * r < tetFaceVal 3 p := hall 3 (by simp)
  rcases hhit with ⟨w, hwK, hwB⟩
  rw [Metric.mem_ball, dist_eq_norm] at hwB
  have hface_ub : ∀ f : Fin 4, tetFaceVal f p < 1 + √3 * r := by
    intro f
    have hdiff : tetFaceVal f p - tetFaceVal f w = √3 * inner ℝ (p - w) (tetFaceNormal f) := by
      rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
    have hcs := (abs_le.mp (abs_real_inner_le_norm (p - w) (tetFaceNormal f))).2
    rw [tetFaceNormal_norm, mul_one, norm_sub_rev] at hcs
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hwm : tetFaceVal f w ≤ 1 := (mem_Ktet_iff w).mp hwK f
    nlinarith
  have hp_lt_one_add : ∀ i : Fin 3, p i - 1 < r := by
    intro i
    have hw_le : w i ≤ 1 := (abs_le.mp (by
      rcases Ktet_coords_le_one hwK with ⟨h0, h1, h2⟩
      fin_cases i <;> assumption)).2
    have hdiff : p i - w i ≤ ‖w - p‖ := by
      have h1 : |w i - p i| ≤ ‖w - p‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - p) i
      linarith [(abs_le.mp h1).1]
    linarith
  rcases exists_s3_sorted_perm (p - tetVert 0) with ⟨σ, hcb, hba⟩
  set a : ℝ := (p - tetVert 0) (σ 0)
  set b : ℝ := (p - tetVert 0) (σ 1)
  set c : ℝ := (p - tetVert 0) (σ 2)
  have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 = ‖p - tetVert 0‖ ^ 2 := by
    rw [norm_sq_E_eq]
    have hperm : ∑ i : Fin 3, ((p - tetVert 0) (σ i)) ^ 2 = ∑ i : Fin 3, ((p - tetVert 0) i) ^ 2 :=
      Equiv.sum_comp σ (fun i => ((p - tetVert 0) i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hperm
    exact hperm
  have hsum_coord : a + b + c = (p 0 - 1) + (p 1 - 1) + (p 2 - 1) := by
    have hperm : ∑ i : Fin 3, (p - tetVert 0) (σ i) = ∑ i : Fin 3, (p - tetVert 0) i :=
      Equiv.sum_comp σ (fun i => (p - tetVert 0) i)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hperm
    simp only [tetVert, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hperm
    exact hperm
  have ha_lt : a < r := by
    have := hp_lt_one_add (σ 0)
    have heq : a = p (σ 0) - 1 := by
      dsimp only [a]; simp only [PiLp.sub_apply, tetVert]
      generalize σ 0 = j; fin_cases j <;> simp
    linarith
  have hcomb : ∀ i : Fin 3,
      -(√3 * r) < (a + b + c) - 2 * ((p - tetVert 0) (σ i)) ∧
      (a + b + c) - 2 * ((p - tetVert 0) (σ i)) < √3 * r := by
    intro i
    have hval : (a + b + c) - 2 * ((p - tetVert 0) (σ i)) =
        (p 0 + p 1 + p 2 - 2 * p (σ i)) - 1 := by
      rw [hsum_coord]
      have heq : (p - tetVert 0) (σ i) = p (σ i) - 1 := by
        simp only [PiLp.sub_apply, tetVert]; generalize σ i = j; fin_cases j <;> simp
      rw [heq]; ring
    rw [hval]
    have h1u := hface_ub 1; have h2u := hface_ub 2; have h3u := hface_ub 3
    simp only [tetFaceVal] at hf1 hf2 hf3 h1u h2u h3u
    match σ i with
    | 0 => constructor <;> linarith
    | 1 => constructor <;> linarith
    | 2 => constructor <;> linarith
  set X : ℝ := a + b - c
  set Y : ℝ := -a + b + c
  have hX_lt : X < √3 * r := by
    have := (hcomb 2).2; have heq : (a + b + c) - 2 * c = X := by dsimp only [X]; ring
    linarith
  have hY_gt : -(√3 * r) < Y := by
    have := (hcomb 0).1; have heq : (a + b + c) - 2 * a = Y := by dsimp only [Y]; ring
    linarith
  have hY_lt : Y < √3 * r := by
    have := (hcomb 0).2; have heq : (a + b + c) - 2 * a = Y := by dsimp only [Y]; ring
    linarith
  have hX_nn : 0 ≤ X := by
    have hf0_lt : tetFaceVal 0 p < 1 := by
      have h1 := (hcomb 0).1; have h2 := (hcomb 1).1; have h3 := (hcomb 2).1
      have hsum_gt : -(3 * √3 * r) < a + b + c := by linarith
      have hr3 : 3 * √3 * r < 1 := by nlinarith [sqrt_three_lt]
      simp only [tetFaceVal]; linarith [hsum_coord]
    rw [interior_Ktet_eq, Set.mem_ofPred_eq, forall_fin4_iff] at hp_out
    push Not at hp_out
    have hge1 : 1 ≤ tetFaceVal 1 p ∨ 1 ≤ tetFaceVal 2 p ∨ 1 ≤ tetFaceVal 3 p := by
      by_contra hlt; push Not at hlt
      exact not_lt.mpr (hp_out hf0_lt hlt.1 hlt.2.1) hlt.2.2
    have hmax_ge : 0 ≤ max ((a + b + c) - 2 * a) (max ((a + b + c) - 2 * b) ((a + b + c) - 2 * c)) := by
      have hall_ge : ∃ i : Fin 3, 0 ≤ (a + b + c) - 2 * ((p - tetVert 0) (σ i)) := by
        have h123 : ∃ j : Fin 3, 1 ≤ p 0 + p 1 + p 2 - 2 * p j := by
          rcases hge1 with h | h | h
          · exact ⟨0, by simp only [tetFaceVal] at h; linarith⟩
          · exact ⟨1, by simp only [tetFaceVal] at h; linarith⟩
          · exact ⟨2, by simp only [tetFaceVal] at h; linarith⟩
        rcases h123 with ⟨j, hj⟩
        refine ⟨σ.symm j, ?_⟩
        rw [Equiv.apply_symm_apply, hsum_coord]
        have heq : (p - tetVert 0) j = p j - 1 := by simp only [PiLp.sub_apply, tetVert]; fin_cases j <;> simp
        rw [heq]; linarith
      rcases hall_ge with ⟨i, hi⟩
      fin_cases i
      · exact le_trans hi (le_max_left _ _)
      · exact le_trans hi (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans hi (le_trans (le_max_right _ _) (le_max_right _ _))
    have htop : max ((a + b + c) - 2 * a) (max ((a + b + c) - 2 * b) ((a + b + c) - 2 * c)) = X := by
      dsimp only [X]
      rw [max_eq_right (by linarith : (a + b + c) - 2 * b ≤ (a + b + c) - 2 * c),
        max_eq_right (by linarith : (a + b + c) - 2 * a ≤ (a + b + c) - 2 * c)]; ring
    linarith
  have hsq_lt : a ^ 2 + b ^ 2 + c ^ 2 < (9 / 2 : ℝ) * r ^ 2 := by
    have hX2 : X ^ 2 < 3 * r ^ 2 := by
      have hsq3 : (√3 * r) ^ 2 = 3 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [hX_nn, hX_lt, hsq3]
    have hY2 : Y ^ 2 < 3 * r ^ 2 := by
      have hsq3 : (√3 * r) ^ 2 = 3 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [hY_gt, hY_lt, hsq3]
    rcases le_or_gt a 0 with ha_le | ha_pos
    ·
      have hid : 3 * Y ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) =
          8 * (a - b) ^ 2 + X ^ 2 + 12 * (-a) * (a - b) + 4 * (-a) * X + 8 * (a - b) * X := by
        dsimp only [X, Y]; ring
      have hge0 : 0 ≤ 8 * (a - b) ^ 2 + X ^ 2 + 12 * (-a) * (a - b) + 4 * (-a) * X + 8 * (a - b) * X := by
        have h1 : 0 ≤ -a := by linarith
        have h2 : 0 ≤ a - b := by linarith
        nlinarith only [h1, h2, hX_nn, sq_nonneg (a - b), sq_nonneg X]
      linarith
    ·
      have hid : 4 * (a ^ 2 + b ^ 2 + c ^ 2) = 8 * a ^ 2 - 4 * a * (X - Y) + 2 * X ^ 2 + 2 * Y ^ 2 := by
        dsimp only [X, Y]; ring
      have ha2 : a ^ 2 < r ^ 2 := by nlinarith only [ha_pos, ha_lt]
      have hXY_ge : 0 ≤ X - Y := by dsimp only [X, Y]; linarith
      have hXY_le : X + Y ≤ 2 * a := by dsimp only [X, Y]; linarith
      rcases le_or_gt 0 Y with hY_nn | hY_neg
      · have hsq_sum : X ^ 2 + Y ^ 2 ≤ 4 * a ^ 2 := by
          have : (X + Y) ^ 2 ≤ (2 * a) ^ 2 := by nlinarith only [hX_nn, hY_nn, hXY_le]
          nlinarith only [this, hX_nn, hY_nn]
        nlinarith only [hid, ha_pos, hXY_ge, hsq_sum, ha2]
      · rcases le_or_gt (2 * a) (X - Y) with hbig | hsmall
        · nlinarith only [hid, ha_pos, hbig, hX2, hY2]
        · have hsq_sum : X ^ 2 + Y ^ 2 < 4 * a ^ 2 := by
            have : (X - Y) ^ 2 < (2 * a) ^ 2 := by nlinarith only [hX_nn, hY_neg, hsmall]
            nlinarith only [this, hX_nn, hY_neg]
          nlinarith only [hid, ha_pos, hXY_ge, hsq_sum, ha2]
  have hkap_sq : (9 / 2 : ℝ) * r ^ 2 < ‖p - tetVert 0‖ ^ 2 := by
    have hk : (9 / 2 : ℝ) < kappaParam ^ 2 := by unfold kappaParam; norm_num
    have h1 : (kappaParam * r) ^ 2 ≤ ‖p - tetVert 0‖ ^ 2 := by
      have hnn : 0 ≤ kappaParam * r := by unfold kappaParam; positivity
      nlinarith only [hdist0, hnn]
    nlinarith only [hk, h1, sq_pos_of_pos hr_pos]
  linarith

theorem Ktet_ball_classification {p : E} {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1 / 10)
    (hp_out : p ∉ interior Ktet)
    (hvert : ∀ i : Fin 4, kappaParam * r ≤ ‖p - tetVert i‖)
    (hhit : (Ktet ∩ Metric.ball p r).Nonempty) :
    ∃ f1 f2 : Fin 4, f1 ≠ f2 ∧
      (∀ y ∈ Metric.ball p r, y ∈ Ktet ↔ tetFaceVal f1 y ≤ 1 ∧ tetFaceVal f2 y ≤ 1) ∧
      (∀ y ∈ Metric.ball p r, y ∈ interior Ktet ↔ tetFaceVal f1 y < 1 ∧ tetFaceVal f2 y < 1) := by
  have hnot3 : ∀ i : Fin 4, ∃ f : Fin 4, f ≠ i ∧ tetFaceVal f p ≤ 1 - √3 * r := by
    intro i
    rcases exists_td_map_vert_to_zero i with ⟨Q, hQK, _, hQvi⟩
    have hQp_out : Q p ∉ interior Ktet := by
      intro hm; apply hp_out
      have hset : Ktet = Q.toHomeomorph ⁻¹' Ktet := by ext y; exact (hQK y).symm
      rw [hset, ← Q.toHomeomorph.preimage_interior]; exact hm
    have hQdist0 : kappaParam * r ≤ ‖Q p - tetVert 0‖ := by
      have : Q p - tetVert 0 = Q (p - tetVert i) := by rw [map_sub, hQvi]; rfl
      rw [this, Q.norm_map]; exact hvert i
    have hQhit : (Ktet ∩ Metric.ball (Q p) r).Nonempty := by
      rcases hhit with ⟨w, hwK, hwB⟩
      refine ⟨Q w, (hQK w).mpr hwK, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hwB ⊢
      rwa [← map_sub, Q.norm_map]
    rcases not_all_three_incident_faces_hit hr_pos hr_lt hQp_out hQdist0 hQhit with ⟨f', hf'_mem, hf'_le⟩
    have hface_strict_Qp : ∀ z ∈ Metric.ball (Q p) r, tetFaceVal f' z < 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hlin : tetFaceVal f' z - tetFaceVal f' (Q p) =
          √3 * inner ℝ (z - Q p) (tetFaceNormal f') := by
        rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
      have hcs := (abs_le.mp (abs_real_inner_le_norm (z - Q p) (tetFaceNormal f'))).2
      rw [tetFaceNormal_norm, mul_one] at hcs
      have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hQvi_symm : Q.symm (tetVert 0) = tetVert i := by
      have := congrArg Q.symm hQvi; rw [Q.symm_apply_apply] at this; exact this.symm
    have hvert_norm : ∀ j : Fin 4, tetFaceNormal j = (-(1 / √3)) • tetVert j := fun j => by
      fin_cases j <;> ext m <;> fin_cases m <;> simp [tetFaceNormal, tetVert, neg_div]
    have hQsymm_vert : ∀ j : Fin 4, ∃ k : Fin 4, Q.symm (tetVert j) = tetVert k := by
      intro j
      have hQinv_K : ∀ y, Q.symm y ∈ Ktet ↔ y ∈ Ktet := fun y => by
        have := hQK (Q.symm y); simpa using this.symm
      have hmK : Q.symm (tetVert j) ∈ Ktet := (hQinv_K _).mpr (tetVert_mem_Ktet j)
      have hnm : ‖Q.symm (tetVert j)‖ ^ 2 = 3 := by
        rw [Q.symm.norm_map, norm_sq_E_eq]; fin_cases j <;> simp [tetVert] <;> norm_num
      rcases Ktet_coords_le_one hmK with ⟨c0, c1, c2⟩
      set v : E := Q.symm (tetVert j)
      have h0sq : v 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (v 0), abs_le.mp c0]
      have h1sq : v 1 ^ 2 ≤ 1 := by nlinarith [sq_abs (v 1), abs_le.mp c1]
      have h2sq : v 2 ^ 2 ≤ 1 := by nlinarith [sq_abs (v 2), abs_le.mp c2]
      rw [norm_sq_E_eq] at hnm
      have hv0 : v 0 = 1 ∨ v 0 = -1 := by
        have : v 0 ^ 2 = 1 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq (v 0) 1 (by simpa using this) with h | h <;> simp [h]
      have hv1 : v 1 = 1 ∨ v 1 = -1 := by
        have : v 1 ^ 2 = 1 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq (v 1) 1 (by simpa using this) with h | h <;> simp [h]
      have hv2 : v 2 = 1 ∨ v 2 = -1 := by
        have : v 2 ^ 2 = 1 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq (v 2) 1 (by simpa using this) with h | h <;> simp [h]
      have hmK' := hmK; rw [mem_Ktet_iff, forall_fin4_iff] at hmK'
      simp only [tetFaceVal] at hmK'
      rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact ⟨0, by ext m; fin_cases m <;> simp [tetVert, h0, h1, h2]⟩
      · exfalso; linarith [hmK'.2.2.2]
      · exfalso; linarith [hmK'.2.2.1]
      · exact ⟨1, by ext m; fin_cases m <;> simp [tetVert, h0, h1, h2]⟩
      · exfalso; linarith [hmK'.2.1]
      · exact ⟨2, by ext m; fin_cases m <;> simp [tetVert, h0, h1, h2]⟩
      · exact ⟨3, by ext m; fin_cases m <;> simp [tetVert, h0, h1, h2]⟩
      · exfalso; linarith [hmK'.1]
    rcases hQsymm_vert f' with ⟨f, hf_eq⟩
    have hf_ne : f ≠ i := by
      intro heq; subst heq
      have hf'0 : f' = 0 := tetVert_injective (Q.symm.injective (hf_eq.trans hQvi_symm.symm))
      simp [hf'0] at hf'_mem
    refine ⟨f, hf_ne, ?_⟩
    have hval_eq : tetFaceVal f p = tetFaceVal f' (Q p) := by
      rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, hvert_norm f, hvert_norm f',
        ← hf_eq, ← map_smul, ← Q.inner_map_map, Q.apply_symm_apply]
    linarith
  rcases hnot3 0 with ⟨fa, _, hfa⟩
  rcases hnot3 fa with ⟨fb, hfb_ne, hfb⟩
  have hstrict : ∀ f ∈ ({fa, fb} : Finset (Fin 4)), ∀ y ∈ Metric.ball p r, tetFaceVal f y < 1 := by
    intro f hf y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hle : tetFaceVal f p ≤ 1 - √3 * r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> assumption
    have hlin : tetFaceVal f y - tetFaceVal f p = √3 * inner ℝ (y - p) (tetFaceNormal f) := by
      rw [tetFaceVal_eq_inner, tetFaceVal_eq_inner, inner_sub_left]; ring
    have hcs := (abs_le.mp (abs_real_inner_le_norm (y - p) (tetFaceNormal f))).2
    rw [tetFaceNormal_norm, mul_one] at hcs
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hex_comp : ∃ f1 f2 : Fin 4, f1 ≠ f2 ∧ ∀ f : Fin 4, f = f1 ∨ f = f2 ∨ f = fa ∨ f = fb := by
    let S : Finset (Fin 4) := (Finset.univ.erase fa).erase fb
    have hcard : S.card = 2 := by
      have hfb_mem : fb ∈ Finset.univ.erase fa := Finset.mem_erase.mpr ⟨hfb_ne, Finset.mem_univ fb⟩
      rw [Finset.card_erase_of_mem hfb_mem, Finset.card_erase_of_mem (Finset.mem_univ fa),
        Finset.card_univ, Fintype.card_fin]
    rcases Finset.card_eq_two.mp hcard with ⟨f1, f2, hne12, hS⟩
    refine ⟨f1, f2, hne12, fun f => ?_⟩
    by_cases hfa' : f = fa
    · exact Or.inr (Or.inr (Or.inl hfa'))
    · by_cases hfb' : f = fb
      · exact Or.inr (Or.inr (Or.inr hfb'))
      · have hfS : f ∈ S := Finset.mem_erase.mpr ⟨hfb', Finset.mem_erase.mpr ⟨hfa', Finset.mem_univ f⟩⟩
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hfS
        rcases hfS with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  rcases hex_comp with ⟨f1, f2, hne12, hcov⟩
  refine ⟨f1, f2, hne12, ?_, ?_⟩
  · intro y hy
    rw [mem_Ktet_iff]
    refine ⟨fun h => ⟨h f1, h f2⟩, fun ⟨h1, h2⟩ f => ?_⟩
    rcases hcov f with rfl | rfl | hfa_eq | hfb_eq
    · exact h1
    · exact h2
    · rw [hfa_eq]; exact (hstrict fa (by simp) y hy).le
    · rw [hfb_eq]; exact (hstrict fb (by simp) y hy).le
  · intro y hy
    rw [interior_Ktet_eq, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h f1, h f2⟩, fun ⟨h1, h2⟩ f => ?_⟩
    rcases hcov f with rfl | rfl | hfa_eq | hfb_eq
    · exact h1
    · exact h2
    · rw [hfa_eq]; exact hstrict fa (by simp) y hy
    · rw [hfb_eq]; exact hstrict fb (by simp) y hy

theorem tet_edgeLine_proj (f1 f2 : Fin 4) (hne : f1 ≠ f2) (p : E) :
    ∃ q0 : E, tetFaceVal f1 q0 = 1 ∧ tetFaceVal f2 q0 = 1 ∧
      ∀ y : E, tetFaceVal f1 y = 1 → tetFaceVal f2 y = 1 → ‖p - q0‖ ≤ ‖p - y‖ := by
  have hex_v_lt : ∀ a b : Fin 4, a < b → ∃ v1 v2 : E, v1 ≠ v2 ∧
      tetFaceVal a v1 = 1 ∧ tetFaceVal b v1 = 1 ∧
      tetFaceVal a v2 = 1 ∧ tetFaceVal b v2 = 1 ∧
      ∀ y : E, tetFaceVal a y = 1 → tetFaceVal b y = 1 →
        ∃ t : ℝ, y = v1 + t • (v2 - v1) := by
    intro a b hab
    match a, b with
    | 0, 1 =>
      exact ⟨tetVert 2, tetVert 3, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(y 2 + 1) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 0, 2 =>
      exact ⟨tetVert 1, tetVert 3, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(y 2 + 1) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 0, 3 =>
      exact ⟨tetVert 1, tetVert 2, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(y 1 + 1) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 1, 2 =>
      exact ⟨tetVert 0, tetVert 3, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(1 - y 0) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 1, 3 =>
      exact ⟨tetVert 0, tetVert 2, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(1 - y 0) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 2, 3 =>
      exact ⟨tetVert 0, tetVert 1, fun h => absurd (tetVert_injective h) (by decide),
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        by simp [tetFaceVal, tetVert], by simp [tetFaceVal, tetVert],
        fun y h1 h2 => ⟨(1 - y 1) / 2, by ext i; simp [tetFaceVal] at h1 h2; fin_cases i <;> (simp [tetVert]; linarith)⟩⟩
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => exact absurd hab (by decide)
  have hex_v : ∃ v1 v2 : E, v1 ≠ v2 ∧
      tetFaceVal f1 v1 = 1 ∧ tetFaceVal f2 v1 = 1 ∧
      tetFaceVal f1 v2 = 1 ∧ tetFaceVal f2 v2 = 1 ∧
      ∀ y : E, tetFaceVal f1 y = 1 → tetFaceVal f2 y = 1 →
        ∃ t : ℝ, y = v1 + t • (v2 - v1) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hex_v_lt f1 f2 hlt
    · rcases hex_v_lt f2 f1 hgt with ⟨v1, v2, hvne, h21, h11, h22, h12, hpar⟩
      exact ⟨v1, v2, hvne, h11, h21, h12, h22, fun y h1 h2 => hpar y h2 h1⟩
  rcases hex_v with ⟨v1, v2, hvne, h11, h21, h12, h22, hparam⟩
  set d : E := v2 - v1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hvne.symm
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  set t0 : ℝ := inner ℝ (p - v1) d / ‖d‖ ^ 2
  set q0 : E := v1 + t0 • d
  have hlin_f : ∀ f : Fin 4, ∀ t : ℝ, tetFaceVal f (v1 + t • d) =
      (1 - t) * tetFaceVal f v1 + t * tetFaceVal f v2 := fun f t => by
    fin_cases f <;> simp only [tetFaceVal, d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  refine ⟨q0, by rw [hlin_f, h11, h12]; ring, by rw [hlin_f, h21, h22]; ring, ?_⟩
  intro y hy1 hy2
  rcases hparam y hy1 hy2 with ⟨t, rfl⟩
  have horth : inner ℝ (p - q0) d = 0 := by
    have h1 : p - q0 = (p - v1) - t0 • d := by dsimp only [q0]; abel
    rw [h1, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, t0]; field_simp [hd_pos.ne']; ring
  have hsq : ‖p - q0‖ ^ 2 ≤ ‖p - (v1 + t • d)‖ ^ 2 := by
    have hdiff : p - (v1 + t • d) = (p - q0) + (t0 - t) • d := by dsimp only [q0]; rw [sub_smul]; abel
    rw [hdiff, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(t0 - t) • d‖]
  nlinarith [norm_nonneg (p - q0), norm_nonneg (p - (v1 + t • d))]

end TetrahedronPacking
