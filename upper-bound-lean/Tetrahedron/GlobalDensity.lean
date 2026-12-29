module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.Closure
public import Tetrahedron.VertexBound
import Mathlib.Topology.Instances.ENNReal.Lemmas


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory Filter
open scoped ENNReal BigOperators


lemma ball_inv_sqrt_three_subset_interior_rigidBody (g : E × (E ≃ₗᵢ[ℝ] E)) :
    Metric.ball g.1 (1 / √3) ⊆ interior (rigidBody g) := by
  intro y hy
  rw [interior_rigidBody_mem_iff]
  apply ball_inv_sqrt_three_subset_interior_Ktet
  rw [Metric.mem_ball, dist_zero_right, g.2.symm.norm_map]
  simpa [Metric.mem_ball, dist_eq_norm] using hy

lemma rigidBody_subset_closedBall_sqrt3 (g : E × (E ≃ₗᵢ[ℝ] E)) :
    rigidBody g ⊆ Metric.closedBall g.1 √3 := by
  rintro y ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, g.2.norm_map]
  simpa [Metric.mem_closedBall, dist_zero_right] using Ktet_subset_closedBall_sqrt3 hx

lemma volume_rigidBody (g : E × (E ≃ₗᵢ[ℝ] E)) :
    volume (rigidBody g) = ENNReal.ofReal (8 / 3) := by
  have h1 : rigidBody g = (fun y => (-g.1) + y) ⁻¹' (g.2 '' Ktet) := by
    ext y; simp only [rigidBody, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by abel⟩
    · rintro ⟨x, hx, hxy⟩; refine ⟨x, hx, ?_⟩
      calc g.1 + g.2 x = g.1 + (-g.1 + y) := by rw [hxy]
        _ = y := by abel
  have h2 : g.2 '' Ktet = g.2.symm ⁻¹' Ktet := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨g.2.symm z, hz, g.2.apply_symm_apply z⟩
  rw [h1, measure_preimage_add, h2,
    g.2.symm.measurePreserving.measure_preimage_emb g.2.symm.toHomeomorph.measurableEmbedding,
    volume_Ktet_eq]

lemma measurableSet_rigidBody (g : E × (E ≃ₗᵢ[ℝ] E)) : MeasurableSet (rigidBody g) := by
  have hpre : rigidBody g = (fun y => g.2.symm (y - g.1)) ⁻¹' Ktet := by
    ext y; exact rigidBody_mem_iff g y
  rw [hpre]
  exact Ktet_measurable.preimage
    (g.2.symm.continuous.comp (continuous_id.sub continuous_const)).measurable

lemma packing_ball_finset_card_le {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {R : ℝ} (hR : 0 < R) (F : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hFP : ∀ g ∈ F, g ∈ P ∧ (rigidBody g ∩ Metric.ball (0 : E) R).Nonempty) :
    (F.card : ℝ) ≤ 6 * (R + 3) ^ 3 := by
  have hdisj : Set.PairwiseDisjoint (F : Set (E × (E ≃ₗᵢ[ℝ] E))) (fun g => Metric.ball g.1 (1 / √3)) := by
    intro g1 hg1 g2 hg2 hne
    change Disjoint (Metric.ball g1.1 (1 / √3)) (Metric.ball g2.1 (1 / √3))
    exact (hP (hFP g1 hg1).1 (hFP g2 hg2).1 hne).mono
      (ball_inv_sqrt_three_subset_interior_rigidBody g1)
      (ball_inv_sqrt_three_subset_interior_rigidBody g2)
  have hsub : (⋃ g ∈ F, Metric.ball g.1 (1 / √3)) ⊆ Metric.ball (0 : E) (R + 3) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨g, hgF, hyB⟩
    rcases (hFP g hgF).2 with ⟨z, hzR, hzB⟩
    have hzg : ‖z - g.1‖ ≤ √3 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using rigidBody_subset_closedBall_sqrt3 g hzR
    have hz0 : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzB
    have hyg : ‖y - g.1‖ < 1 / √3 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - g.1‖ + ‖z - g.1‖ + ‖z‖ := by
      have : y = (y - g.1) - (z - g.1) + z := by abel
      calc ‖y‖ = ‖(y - g.1) - (z - g.1) + z‖ := by rw [← this]
        _ ≤ ‖(y - g.1) - (z - g.1)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖y - g.1‖ + ‖z - g.1‖ + ‖z‖ := by linarith [norm_sub_le (y - g.1) (z - g.1)]
    linarith [sqrt_three_lt, inv_sqrt_three_lt]
  have hinv_pos : (0 : ℝ) < 1 / √3 := by positivity
  have hvol : (F.card : ℝ≥0∞) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) ≤
      ENNReal.ofReal (6 * (R + 3) ^ 3) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) := by
    have h1 : (F.card : ℝ≥0∞) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) =
        volume (⋃ g ∈ F, Metric.ball g.1 (1 / √3)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      have heq : ∀ g : E × (E ≃ₗᵢ[ℝ] E), volume (Metric.ball g.1 (1 / √3)) = ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) :=
        fun g => volume_ball_E g.1 hinv_pos.le
      simp_rw [heq]; simp
    have h2 : volume (Metric.ball (0 : E) (R + 3)) ≤
        ENNReal.ofReal (6 * (R + 3) ^ 3) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) := by
      rw [volume_ball_E (0 : E) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h6 : (1 : ℝ) ≤ 6 * (1 / √3) ^ 3 := by
        have hsq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hcube : (1 / √3 : ℝ) ^ 3 = (1 / 3) * (1 / √3) := by rw [pow_succ, hsq]
        rw [hcube]; linarith [inv_sqrt_three_gt]
      have hpiR : 0 ≤ 4 * π / 3 * (R + 3) ^ 3 := by positivity
      calc 4 * π / 3 * (R + 3) ^ 3 = 1 * (4 * π / 3 * (R + 3) ^ 3) := by ring
        _ ≤ (6 * (1 / √3) ^ 3) * (4 * π / 3 * (R + 3) ^ 3) := mul_le_mul_of_nonneg_right h6 hpiR
        _ = 6 * (R + 3) ^ 3 * (4 * π / 3 * (1 / √3) ^ 3) := by ring
    exact le_trans (h1 ▸ measure_mono hsub) h2
  have hc_pos : 0 < 4 * π / 3 * (1 / √3) ^ 3 := by positivity
  have hle := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp hvol
  rw [← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

lemma packing_ball_finite {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P) {R : ℝ} (hR : 0 < R) :
    ({ g ∈ P | (rigidBody g ∩ Metric.ball (0 : E) R).Nonempty }).Finite := by
  by_contra hinf
  let N : ℕ := Nat.floor (6 * (R + 3) ^ 3) + 1
  rcases Set.Infinite.exists_subset_card_eq hinf N with ⟨F, hFsub, hFcard⟩
  have hle := packing_ball_finset_card_le hP hR F (fun g hg => hFsub hg)
  rw [hFcard] at hle
  have hlt : 6 * (R + 3) ^ 3 < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  linarith

lemma packing_shell_card_le {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {R : ℝ} (hR : 40 ≤ R) (F : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF : ∀ g ∈ F, g ∈ P ∧ R - 5 < ‖g.1‖ ∧ ‖g.1‖ < R + 8) :
    (F.card : ℝ) ≤ 350 * R ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (F : Set (E × (E ≃ₗᵢ[ℝ] E))) (fun g => Metric.ball g.1 (1 / √3)) := by
    intro g1 hg1 g2 hg2 hne
    change Disjoint (Metric.ball g1.1 (1 / √3)) (Metric.ball g2.1 (1 / √3))
    exact (hP (hF g1 hg1).1 (hF g2 hg2).1 hne).mono
      (ball_inv_sqrt_three_subset_interior_rigidBody g1)
      (ball_inv_sqrt_three_subset_interior_rigidBody g2)
  have hsub : (⋃ g ∈ F, Metric.ball g.1 (1 / √3)) ⊆ Metric.ball (0 : E) (R + 9) \ Metric.ball (0 : E) (R - 6) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨g, hgF, hyB⟩
    have hyg : ‖y - g.1‖ < 1 / √3 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    have hinv_lt1 : 1 / √3 < 1 := by linarith [inv_sqrt_three_lt]
    have hg1 := (hF g hgF).2.1
    have hg2 := (hF g hgF).2.2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have : ‖y‖ ≤ ‖y - g.1‖ + ‖g.1‖ := by
        have h : y = (y - g.1) + g.1 := by abel
        calc ‖y‖ = ‖(y - g.1) + g.1‖ := by rw [← h]
          _ ≤ ‖y - g.1‖ + ‖g.1‖ := norm_add_le _ _
      linarith
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have : ‖g.1‖ ≤ ‖y - g.1‖ + ‖y‖ := by
        have h : g.1 = y - (y - g.1) := by abel
        calc ‖g.1‖ = ‖y - (y - g.1)‖ := by rw [← h]
          _ ≤ ‖y‖ + ‖y - g.1‖ := norm_sub_le _ _
          _ = ‖y - g.1‖ + ‖y‖ := add_comm _ _
      linarith
  have hinv_pos : (0 : ℝ) < 1 / √3 := by positivity
  have hvol_shell : volume (Metric.ball (0 : E) (R + 9) \ Metric.ball (0 : E) (R - 6)) =
      ENNReal.ofReal (((R + 9) ^ 3 - (R - 6) ^ 3) * (4 * π / 3)) := by
    have hR6 : 0 ≤ R - 6 := by linarith
    rw [measure_sdiff (Metric.ball_subset_ball (by linarith)) Metric.isOpen_ball.nullMeasurableSet
      (by rw [volume_ball_E (0 : E) hR6]; exact ENNReal.ofReal_ne_top),
      volume_ball_E (0 : E) (by linarith), volume_ball_E (0 : E) hR6,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have h1 : (F.card : ℝ≥0∞) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) =
      volume (⋃ g ∈ F, Metric.ball g.1 (1 / √3)) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    have heq : ∀ g : E × (E ≃ₗᵢ[ℝ] E), volume (Metric.ball g.1 (1 / √3)) = ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) :=
      fun g => volume_ball_E g.1 hinv_pos.le
    simp_rw [heq]; simp
  have hvol := le_trans (h1 ▸ measure_mono hsub) (le_of_eq hvol_shell)
  have h6 : ENNReal.ofReal (((R + 9) ^ 3 - (R - 6) ^ 3) * (4 * π / 3)) ≤
      ENNReal.ofReal (350 * R ^ 2) * ENNReal.ofReal (4 * π / 3 * (1 / √3) ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcube : (1 / √3 : ℝ) ^ 3 = (1 / 3) * (1 / √3) := by
      rw [pow_succ, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h6' : (1 : ℝ) / 6 < (1 / √3) ^ 3 := by rw [hcube]; linarith [inv_sqrt_three_gt]
    have hpoly : (R + 9) ^ 3 - (R - 6) ^ 3 ≤ 55 * R ^ 2 := by nlinarith
    have hmid : (R + 9) ^ 3 - (R - 6) ^ 3 ≤ 350 * R ^ 2 * (1 / √3) ^ 3 := by nlinarith [sq_nonneg R]
    have hpi : 0 ≤ 4 * π / 3 := by positivity
    calc ((R + 9) ^ 3 - (R - 6) ^ 3) * (4 * π / 3)
        ≤ (350 * R ^ 2 * (1 / √3) ^ 3) * (4 * π / 3) := mul_le_mul_of_nonneg_right hmid hpi
      _ = 350 * R ^ 2 * (4 * π / 3 * (1 / √3) ^ 3) := by ring
  have hc_pos : 0 < 4 * π / 3 * (1 / √3) ^ 3 := by positivity
  have hle := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp
    (le_trans hvol h6)
  rw [← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle


private lemma volume_real_le_of_diam {S : Set ℝ} {r : ℝ} (_hr : 0 ≤ r)
    (hdiam : ∀ t1 ∈ S, ∀ t2 ∈ S, |t1 - t2| ≤ 2 * r) :
    volume S ≤ ENNReal.ofReal (2 * r) := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t0, ht0⟩
    have hbdd : BddBelow S := ⟨t0 - 2 * r, fun t ht => by have := (abs_le.mp (hdiam t ht t0 ht0)).1; linarith⟩
    set a : ℝ := sInf S
    have hsub : S ⊆ Set.Icc a (a + 2 * r) := by
      intro t ht; refine ⟨csInf_le hbdd ht, ?_⟩
      by_contra hgt; push Not at hgt
      rcases Real.lt_sInf_add_pos ⟨t0, ht0⟩ (by linarith : 0 < t - (a + 2 * r)) with ⟨t', ht'S, ht'lt⟩
      have := (abs_le.mp (hdiam t ht t' ht'S)).2; linarith
    calc volume S ≤ volume (Set.Icc a (a + 2 * r)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le

private lemma volume_edge_hit_ball_le (g : E × (E ≃ₗᵢ[ℝ] E)) (k : Fin 6) (v : E) {r : ℝ} (hr : 0 ≤ r) :
    volume { t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) | ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ < r } ≤
      ENNReal.ofReal (2 * r) := by
  refine volume_real_le_of_diam hr fun t1 ht1 t2 ht2 => ?_
  have hdiff : |t1 - t2| = ‖(g.1 + g.2 (tetEdgePt k t1)) - (g.1 + g.2 (tetEdgePt k t2))‖ := by
    rw [show (g.1 + g.2 (tetEdgePt k t1)) - (g.1 + g.2 (tetEdgePt k t2)) =
      g.2 (tetEdgePt k t1 - tetEdgePt k t2) by rw [map_sub]; abel, g.2.norm_map, tetEdgePt_dist]
  rw [hdiff]
  have htri : ‖(g.1 + g.2 (tetEdgePt k t1)) - (g.1 + g.2 (tetEdgePt k t2))‖ ≤
      ‖(g.1 + g.2 (tetEdgePt k t1)) - v‖ + ‖(g.1 + g.2 (tetEdgePt k t2)) - v‖ := by
    rw [show (g.1 + g.2 (tetEdgePt k t1)) - (g.1 + g.2 (tetEdgePt k t2)) =
      ((g.1 + g.2 (tetEdgePt k t1)) - v) - ((g.1 + g.2 (tetEdgePt k t2)) - v) by abel]
    exact norm_sub_le _ _
  linarith [ht1.2, ht2.2]

private lemma sum_edge_hit_ball_le (g : E × (E ≃ₗᵢ[ℝ] E)) (v : E) {r : ℝ}
    (hr : 0 ≤ r) (h2r : 2 * r ≤ tTrimParam) :
    ∑ k : Fin 6,
      volume { t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) | ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ < r } ≤
      ENNReal.ofReal (2 * r) := by
  by_cases hex : ∃ k : Fin 6,
      ({ t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) | ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ < r }).Nonempty
  · rcases hex with ⟨k0, t0, ht0I, ht0B⟩
    have hother : ∀ k : Fin 6, k ≠ k0 →
        volume { t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) | ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ < r } = 0 := by
      intro k hne
      have hemp : { t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) | ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ < r } = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro htI
        have hsep := tetEdge_self_dist_ge hne htI ht0I
        have hdist : ‖(g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0))‖ =
            ‖tetEdgePt k t - tetEdgePt k0 t0‖ := by
          rw [show (g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0)) =
            g.2 (tetEdgePt k t - tetEdgePt k0 t0) by rw [map_sub]; abel, g.2.norm_map]
        have htri : ‖(g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0))‖ ≤
            ‖(g.1 + g.2 (tetEdgePt k t)) - v‖ + ‖(g.1 + g.2 (tetEdgePt k0 t0)) - v‖ := by
          rw [show (g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0)) =
            ((g.1 + g.2 (tetEdgePt k t)) - v) - ((g.1 + g.2 (tetEdgePt k0 t0)) - v) by abel]
          exact norm_sub_le _ _
        linarith
      rw [hemp, measure_empty]
    rw [Finset.sum_eq_single k0 (fun k _ hne => hother k hne) (fun h => (h (Finset.mem_univ k0)).elim)]
    exact volume_edge_hit_ball_le g k0 v hr
  · push Not at hex
    rw [Finset.sum_eq_zero fun k _ => by rw [hex k, measure_empty]]; exact bot_le

private lemma sum_edge_dcc_le (g : E × (E ≃ₗᵢ[ℝ] E)) (x : E) {ρ : ℝ}
    (hρ : 0 < ρ) (h2ρ : 2 * ρ ≤ tTrimParam) :
    ∑ k : Fin 6,
      ∫⁻ t in Set.Icc tTrimParam (2 * √2 - tTrimParam), dccWeight x ρ (g.1 + g.2 (tetEdgePt k t)) ≤
      ENNReal.ofReal π := by
  by_cases hex : ∃ k : Fin 6, ∃ t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam),
      g.1 + g.2 (tetEdgePt k t) ∈ Metric.ball x ρ
  · rcases hex with ⟨k0, t0, ht0I, ht0B⟩
    rw [Metric.mem_ball, dist_eq_norm] at ht0B
    have hother : ∀ k : Fin 6, k ≠ k0 →
        ∫⁻ t in Set.Icc tTrimParam (2 * √2 - tTrimParam), dccWeight x ρ (g.1 + g.2 (tetEdgePt k t)) = 0 := by
      intro k hne
      have h0 : Set.EqOn (fun t => dccWeight x ρ (g.1 + g.2 (tetEdgePt k t))) (fun _ => 0)
          (Set.Icc tTrimParam (2 * √2 - tTrimParam)) := by
        intro t htI
        have hnotB : g.1 + g.2 (tetEdgePt k t) ∉ Metric.ball x ρ := by
          rw [Metric.mem_ball, dist_eq_norm, not_lt]
          have hsep := tetEdge_self_dist_ge hne htI ht0I
          have hdist : ‖(g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0))‖ =
              ‖tetEdgePt k t - tetEdgePt k0 t0‖ := by
            rw [show (g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0)) =
              g.2 (tetEdgePt k t - tetEdgePt k0 t0) by rw [map_sub]; abel, g.2.norm_map]
          have htri : ‖(g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0))‖ ≤
              ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ + ‖(g.1 + g.2 (tetEdgePt k0 t0)) - x‖ := by
            rw [show (g.1 + g.2 (tetEdgePt k t)) - (g.1 + g.2 (tetEdgePt k0 t0)) =
              ((g.1 + g.2 (tetEdgePt k t)) - x) - ((g.1 + g.2 (tetEdgePt k0 t0)) - x) by abel]
            exact norm_sub_le _ _
          linarith
        unfold dccWeight; exact Set.indicator_of_notMem hnotB _
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
    rw [Finset.sum_eq_single k0 (fun k _ hne => hother k hne) (fun h => (h (Finset.mem_univ k0)).elim)]
    let a : E := g.1 + g.2 (tetVert (tetEdge k0).1)
    let v : E := (2 * √2)⁻¹ • g.2 (tetVert (tetEdge k0).2 - tetVert (tetEdge k0).1)
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      have hs2 : 0 < 2 * √2 := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2), g.2.norm_map, tetEdge_len k0,
        inv_mul_cancel₀ hs2.ne']
    have hline : ∀ t : ℝ, g.1 + g.2 (tetEdgePt k0 t) = a + t • v := fun t => by
      dsimp only [a, v, tetEdgePt]
      rw [map_add, map_smul, smul_smul, div_eq_mul_inv, add_assoc]
    simp_rw [hline]
    exact le_trans (setLIntegral_le_lintegral _ _) (lintegral_line_chord_le a v x hv hρ)
  · push Not at hex
    have hzero : ∀ k : Fin 6,
        ∫⁻ t in Set.Icc tTrimParam (2 * √2 - tTrimParam), dccWeight x ρ (g.1 + g.2 (tetEdgePt k t)) = 0 := fun k => by
      have h0 : Set.EqOn (fun t => dccWeight x ρ (g.1 + g.2 (tetEdgePt k t))) (fun _ => 0)
          (Set.Icc tTrimParam (2 * √2 - tTrimParam)) := fun t htI => by
        unfold dccWeight; exact Set.indicator_of_notMem (hex k t htI) _
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
    rw [Finset.sum_eq_zero fun k _ => hzero k]; exact bot_le

private lemma lintegral_finset_sum_aux {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → E → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x : E, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫⁻ x : E, f i x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hft]

private lemma packing_tonelli_ub {P : Set (E × (E ≃ₗᵢ[ℝ] E))}
    (F_in : Finset (E × (E ≃ₗᵢ[ℝ] E))) (E_R : Set E) (hmE : MeasurableSet E_R)
    (cleanSet : (E × (E ≃ₗᵢ[ℝ] E)) → Fin 6 → Set ℝ)
    (hF_in_P : ∀ g ∈ F_in, g ∈ P)
    (hclean_sub : ∀ g ∈ F_in, ∀ k : Fin 6, ∀ t ∈ cleanSet g k,
      t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) ∧ isCleanEdgePt P g k t)
    (ψ : ℝ → (E × (E ≃ₗᵢ[ℝ] E)) → Fin 6 → E → ℝ → ℝ≥0∞)
    (hψ_def : ∀ ρ g k x t, ψ ρ g k x t =
      Set.indicator { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k }
        (fun q => dccWeight (g.1 + g.2 (tetEdgePt k q.2)) ρ q.1) (x, t))
    (hmψ : ∀ ρ g, g ∈ F_in → ∀ k : Fin 6, Measurable (fun q : E × ℝ => ψ ρ g k q.1 q.2))
    (ρ : ℝ) (M : ℕ) (hρ0 : 0 < ρ) (h2ρ : 2 * ρ ≤ tTrimParam)
    (hMpt : ∀ x : E, ∀ G : Finset (E × (E ≃ₗᵢ[ℝ] E)),
      (∀ g ∈ G, g ∈ P ∧ ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
        ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < ρ) → G.card ≤ M) :
    (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ ρ g k x t) ≤
    ENNReal.ofReal ((M : ℝ) * π) * volume E_R := by
  classical
  have hswap : (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ ρ g k x t) =
      ∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ x : E, ∫⁻ t : ℝ, ψ ρ g k x t :=
    Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun k _ =>
      (MeasureTheory.lintegral_lintegral_swap (hmψ ρ g hg k).aemeasurable).symm
  rw [hswap]
  have hstep_g : ∀ g ∈ F_in,
      (∑ k : Fin 6, ∫⁻ x : E, ∫⁻ t : ℝ, ψ ρ g k x t) =
      ∫⁻ x : E, ∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t := fun g hg =>
    (lintegral_finset_sum_aux Finset.univ fun k _ => (hmψ ρ g hg k).lintegral_prod_right').symm
  have hstep_all :
      (∑ g ∈ F_in, ∫⁻ x : E, ∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t) =
      ∫⁻ x : E, ∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t :=
    (lintegral_finset_sum_aux F_in fun g hg =>
      Finset.measurable_sum Finset.univ fun k _ => (hmψ ρ g hg k).lintegral_prod_right').symm
  rw [Finset.sum_congr rfl hstep_g, hstep_all]
  have hpt : ∀ x : E,
      (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t) ≤
      Set.indicator E_R (fun _ => ENNReal.ofReal ((M : ℝ) * π)) x := by
    intro x
    by_cases hxE : x ∈ E_R
    · rw [Set.indicator_of_mem hxE]
      let G_x : Finset (E × (E ≃ₗᵢ[ℝ] E)) :=
        F_in.filter (fun g => ∃ (k : Fin 6) (t : ℝ), isCleanEdgePt P g k t ∧
          ‖(g.1 + g.2 (tetEdgePt k t)) - x‖ < ρ)
      have hGx_card : G_x.card ≤ M := hMpt x G_x fun g hg => by
        have hm := Finset.mem_filter.mp hg; exact ⟨hF_in_P g hm.1, hm.2⟩
      have hzero_out : ∀ g ∈ F_in, g ∉ G_x →
          ∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t = 0 := by
        intro g hg hnot; apply Finset.sum_eq_zero; intro k _
        have h0 : ∀ t : ℝ, ψ ρ g k x t = 0 := fun t => by
          rw [hψ_def]
          by_cases hmem : (x, t) ∈ { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k }
          · rw [Set.indicator_of_mem hmem]
            have hnotB : x ∉ Metric.ball (g.1 + g.2 (tetEdgePt k t)) ρ := by
              intro hB; rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hB
              exact hnot (Finset.mem_filter.mpr ⟨hg, k, t, (hclean_sub g hg k t hmem.2).2, hB⟩)
            unfold dccWeight; exact Set.indicator_of_notMem hnotB _
          · exact Set.indicator_of_notMem hmem _
        simp_rw [h0]; simp
      rw [← Finset.sum_subset (Finset.filter_subset _ F_in) hzero_out]
      have hper_g : ∀ g ∈ G_x,
          (∑ k : Fin 6, ∫⁻ t : ℝ, ψ ρ g k x t) ≤ ENNReal.ofReal π := by
        intro g hgG
        have hgIn : g ∈ F_in := (Finset.mem_filter.mp hgG).1
        refine le_trans ?_ (sum_edge_dcc_le g x hρ0 h2ρ)
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun t => ?_
        rw [hψ_def]
        by_cases hmem : (x, t) ∈ { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k }
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hclean_sub g hgIn k t hmem.2).1]
          unfold dccWeight
          have hsym : x ∈ Metric.ball (g.1 + g.2 (tetEdgePt k t)) ρ ↔
              g.1 + g.2 (tetEdgePt k t) ∈ Metric.ball x ρ := by simp [Metric.mem_ball, dist_comm]
          by_cases hB : g.1 + g.2 (tetEdgePt k t) ∈ Metric.ball x ρ
          · rw [Set.indicator_of_mem (hsym.mpr hB), Set.indicator_of_mem hB, norm_sub_rev]
          · rw [Set.indicator_of_notMem (mt hsym.mp hB), Set.indicator_of_notMem hB]
        · rw [Set.indicator_of_notMem hmem]; exact bot_le
      calc _ ≤ ∑ _g ∈ G_x, ENNReal.ofReal π := Finset.sum_le_sum hper_g
        _ = (G_x.card : ℝ≥0∞) * ENNReal.ofReal π := by simp
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal π := mul_le_mul_of_nonneg_right (by exact_mod_cast hGx_card) bot_le
        _ = ENNReal.ofReal ((M : ℝ) * π) := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    · rw [Set.indicator_of_notMem hxE]
      have hzero : ∀ g ∈ F_in, ∀ k : Fin 6, (∫⁻ t : ℝ, ψ ρ g k x t) = 0 := by
        intro g _ k
        have h0 : ∀ t : ℝ, ψ ρ g k x t = 0 := fun t => by
          rw [hψ_def]
          exact Set.indicator_of_notMem (s := { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k })
            (fun hm => hxE hm.1) _
        simp_rw [h0]; simp
      rw [Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun k _ => hzero g hg k]
  calc _ ≤ ∫⁻ x : E, Set.indicator E_R (fun _ => ENNReal.ofReal ((M : ℝ) * π)) x := lintegral_mono hpt
    _ = ENNReal.ofReal ((M : ℝ) * π) * volume E_R := by rw [lintegral_indicator hmE, setLIntegral_const]

private lemma packing_ball_density_algebra {R V_U V_E C_tot : ℝ} {n_in n_shell : ℕ}
    (hR : 40 ≤ R) (hCtot_gt : 1 < C_tot)
    (hbCert_eq : bCert = ((617055 / 100000 : ℝ) * (π * rLocParam ^ 2)) / ((8 / 3 : ℝ) * C_tot))
    (hshell_le : (n_shell : ℝ) ≤ 350 * R ^ 2)
    (hpartR : V_U + V_E = 4 * π / 3 * R ^ 3)
    (hU_R : V_U ≤ ((n_in : ℝ) + (n_shell : ℝ)) * (8 / 3))
    (hvoid_R : (n_in : ℝ) * (617055 / 100000) ≤
      (C_tot / (π * rLocParam ^ 2)) * V_E + (n_shell : ℝ) * (192 * RvParam)) :
    V_U / (4 * π / 3 * R ^ 3) ≤ 1 / (1 + bCert) + 1500 / R := by
  have hR_pos : 0 < R := by linarith
  have hCtot_pos : 0 < C_tot := by linarith
  set V_B : ℝ := 4 * π / 3 * R ^ 3
  have hVB_pos : 0 < V_B := by positivity
  have hVE_lb : bCert * V_U - bCert * ((n_shell : ℝ) * (8 / 3)) -
      ((n_shell : ℝ) * (192 * RvParam)) * (π * rLocParam ^ 2 / C_tot) ≤ V_E := by
    have h1 : (n_in : ℝ) * ((617055 / 100000 : ℝ) * (π * rLocParam ^ 2) / C_tot) ≤
        V_E + (n_shell : ℝ) * (192 * RvParam) * (π * rLocParam ^ 2 / C_tot) := by
      have hmul := mul_le_mul_of_nonneg_left hvoid_R (by positivity : 0 ≤ π * rLocParam ^ 2 / C_tot)
      have hl : π * rLocParam ^ 2 / C_tot * ((n_in : ℝ) * (617055 / 100000)) =
          (n_in : ℝ) * ((617055 / 100000 : ℝ) * (π * rLocParam ^ 2) / C_tot) := by ring
      have hr : π * rLocParam ^ 2 / C_tot * ((C_tot / (π * rLocParam ^ 2)) * V_E +
          (n_shell : ℝ) * (192 * RvParam)) =
          V_E + (n_shell : ℝ) * (192 * RvParam) * (π * rLocParam ^ 2 / C_tot) := by
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have hrl : rLocParam ≠ 0 := by unfold rLocParam; norm_num
        field_simp [hpi, hrl, hCtot_pos.ne']
      linarith
    have h2 : (n_in : ℝ) * ((617055 / 100000 : ℝ) * (π * rLocParam ^ 2) / C_tot) =
        bCert * ((n_in : ℝ) * (8 / 3)) := by
      rw [hbCert_eq]; field_simp [hCtot_pos.ne']
    have hb_pos : 0 < bCert := by linarith [bCert_gt]
    have h3 : bCert * (V_U - (n_shell : ℝ) * (8 / 3)) ≤ bCert * ((n_in : ℝ) * (8 / 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb_pos.le
    linarith
  have h1b_pos : 0 < 1 + bCert := by linarith [bCert_gt]
  have hb_lt1 : bCert < 1 := by
    rw [hbCert_eq, div_lt_iff₀ (by positivity)]
    unfold rLocParam; nlinarith [pi_lt_rat, hCtot_gt]
  have herr_coeff : (192 * RvParam) * (π * rLocParam ^ 2 / C_tot) < 1 := by
    have hpi_r : 0 < π * rLocParam ^ 2 := mul_pos Real.pi_pos (by unfold rLocParam; norm_num)
    have h1 : π * rLocParam ^ 2 / C_tot < π * rLocParam ^ 2 := by
      rw [div_lt_iff₀ hCtot_pos]; nlinarith only [hCtot_gt, hpi_r]
    unfold RvParam rLocParam at h1 ⊢; nlinarith [pi_lt_rat]
  have hU_simple : (1 + bCert) * V_U ≤ V_B + 4 * (n_shell : ℝ) := by
    have hfs_nn : 0 ≤ (n_shell : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiv : V_U / V_B ≤ 1 / (1 + bCert) + 4 * (n_shell : ℝ) / V_B := by
    rw [div_le_iff₀ hVB_pos]
    have h1 : V_U ≤ V_B / (1 + bCert) + 4 * (n_shell : ℝ) / (1 + bCert) := by
      rw [← add_div, le_div_iff₀ h1b_pos]; linarith
    have h2 : 4 * (n_shell : ℝ) / (1 + bCert) ≤ 4 * (n_shell : ℝ) :=
      div_le_self (by positivity) (by linarith [bCert_gt])
    have h3 : (1 / (1 + bCert) + 4 * (n_shell : ℝ) / V_B) * V_B =
        V_B / (1 + bCert) + 4 * (n_shell : ℝ) := by field_simp [hVB_pos.ne', h1b_pos.ne']
    linarith
  have htail : 4 * (n_shell : ℝ) / V_B ≤ 1500 / R := by
    rw [div_le_div_iff₀ hVB_pos hR_pos]
    dsimp only [V_B]
    have h1 : 4 * (n_shell : ℝ) * R ≤ 1400 * R ^ 3 := by nlinarith [hshell_le, hR_pos]
    have h2 : 1400 * R ^ 3 ≤ 1500 * (4 * π / 3 * R ^ 3) := by nlinarith [pi_gt_rat, pow_pos hR_pos 3]
    linarith
  linarith

private lemma packing_tonelli_lb {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {R : ℝ} (_hR : 40 ≤ R)
    (F_all F_in : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ h ∈ F_all, h ∈ P)
    (hcover_R5 : ∀ g ∈ P, (rigidBody g ∩ Metric.ball (0 : E) (R + 5)).Nonempty → g ∈ F_all)
    (hF_in_P : ∀ g ∈ F_in, g ∈ P)
    (hF_in_norm : ∀ g ∈ F_in, ‖g.1‖ ≤ R - 5)
    (E_R : Set E) (hER_def : E_R = Metric.ball (0 : E) R \ (⋃ g ∈ P, rigidBody g))
    (hmE : MeasurableSet E_R)
    (cleanSet : (E × (E ≃ₗᵢ[ℝ] E)) → Fin 6 → Set ℝ)
    (hclean_mem : ∀ g ∈ F_in, ∀ k : Fin 6, ∀ t ∈ cleanSet g k,
      (tTrimParam ≤ t ∧ t ≤ 2 * √2 - tTrimParam) ∧ isCleanEdgePt P g k t)
    (hmClean : ∀ g ∈ F_in, ∀ k : Fin 6, MeasurableSet (cleanSet g k))
    (ψ : ℝ → (E × (E ≃ₗᵢ[ℝ] E)) → Fin 6 → E → ℝ → ℝ≥0∞)
    (hψ_def : ∀ ρ g k x t, ψ ρ g k x t =
      Set.indicator { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k }
        (fun q => dccWeight (g.1 + g.2 (tetEdgePt k q.2)) ρ q.1) (x, t))
    (hmψ : ∀ ρ g, g ∈ F_in → ∀ k : Fin 6, Measurable (fun q : E × ℝ => ψ ρ g k q.1 q.2)) :
    ∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k) ≤
      ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2)) *
        (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho0Param g k x t) +
      ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2)) *
        (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho1Param g k x t) +
      ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2)) *
        (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho4Param g k x t) +
      ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2)) *
        (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho5Param g k x t) := by
  let c0_coeff : ℝ≥0∞ := ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2))
  let c1_coeff : ℝ≥0∞ := ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2))
  let c4_coeff : ℝ≥0∞ := ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2))
  let c5_coeff : ℝ≥0∞ := ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2))
  change _ ≤ c0_coeff * _ + c1_coeff * _ + c4_coeff * _ + c5_coeff * _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hg_norm : ‖g.1‖ ≤ R - 5 := hF_in_norm g hg
  have hinner : ∀ t : ℝ,
      Set.indicator (cleanSet g k) (fun _ => ENNReal.ofReal 1) t ≤
      c0_coeff * (∫⁻ x : E, ψ rho0Param g k x t) +
      c1_coeff * (∫⁻ x : E, ψ rho1Param g k x t) +
      c4_coeff * (∫⁻ x : E, ψ rho4Param g k x t) +
      c5_coeff * (∫⁻ x : E, ψ rho5Param g k x t) := by
    intro t
    by_cases ht : t ∈ cleanSet g k
    · rw [Set.indicator_of_mem ht]
      have hct := hclean_mem g hg k t ht
      set p : E := g.1 + g.2 (tetEdgePt k t)
      have hball5_sub : Metric.ball p rho5Param ⊆ Metric.ball (0 : E) R := by
        intro x hx
        have hx0K : tetEdgePt k t ∈ Ktet := tetEdgePt_mem_Ktet (k := k) (t := t)
          (by linarith [hct.1.1, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
          (by linarith [hct.1.2, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
        have hp_n : ‖p‖ ≤ ‖g.1‖ + √3 := by
          dsimp only [p]
          calc ‖g.1 + g.2 (tetEdgePt k t)‖ ≤ ‖g.1‖ + ‖g.2 (tetEdgePt k t)‖ := norm_add_le _ _
            _ ≤ ‖g.1‖ + √3 := by
                rw [g.2.norm_map]
                linarith [show ‖tetEdgePt k t‖ ≤ √3 by simpa [Metric.mem_closedBall, dist_zero_right] using Ktet_subset_closedBall_sqrt3 hx0K]
        rw [Metric.mem_ball, dist_eq_norm] at hx; rw [Metric.mem_ball, dist_zero_right]
        have : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
          calc ‖x‖ = ‖(x - p) + p‖ := by congr 1; abel
            _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
        unfold rho5Param s5Param rLocParam at hx; linarith [sqrt_three_lt]
      have hball_sub : ∀ ρ : ℝ, ρ ≤ rho5Param → Metric.ball p ρ ⊆ Metric.ball (0 : E) R :=
        fun ρ hle => (Metric.ball_subset_ball hle).trans hball5_sub
      have hpsi_eq : ∀ ρ : ℝ, ρ ≤ rho5Param →
          (∫⁻ x : E, ψ ρ g k x t) = ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight p ρ x := by
        intro ρ hle
        have hsub := hball_sub ρ hle
        have hset_eq : Metric.ball p ρ ∩ (⋃ h ∈ P, rigidBody h)ᶜ = Metric.ball p ρ ∩ E_R := by
          ext x; rw [hER_def]; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          exact ⟨fun ⟨hxB, hnot⟩ => ⟨hxB, ⟨hsub hxB, hnot⟩⟩, fun ⟨hxB, ⟨_, hnot⟩⟩ => ⟨hxB, hnot⟩⟩
        have hdcc_ind : ∀ x, dccWeight p ρ x = Set.indicator (Metric.ball p ρ) (dccWeight p ρ) x := fun x => by
          by_cases hx : x ∈ Metric.ball p ρ
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]; exact Set.indicator_of_notMem hx _
        have h1 : (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight p ρ x) = ∫⁻ x in E_R, dccWeight p ρ x := by
          have hl : (∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, dccWeight p ρ x) =
              ∫⁻ x in (⋃ h ∈ P, rigidBody h)ᶜ, Set.indicator (Metric.ball p ρ) (dccWeight p ρ) x :=
            lintegral_congr hdcc_ind
          have hr : (∫⁻ x in E_R, dccWeight p ρ x) =
              ∫⁻ x in E_R, Set.indicator (Metric.ball p ρ) (dccWeight p ρ) x :=
            lintegral_congr hdcc_ind
          rw [hl, hr, setLIntegral_indicator Metric.isOpen_ball.measurableSet,
            setLIntegral_indicator Metric.isOpen_ball.measurableSet, hset_eq]
        rw [h1, ← lintegral_indicator hmE]
        refine lintegral_congr fun x => ?_
        rw [hψ_def]
        by_cases hx : x ∈ E_R
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem (show (x, t) ∈ { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k } from ⟨hx, ht⟩)]
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (show (x, t) ∉ { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k } from fun h => hx h.1)]
      rw [hpsi_eq rho0Param (by unfold rho0Param rho5Param s0Param s5Param rLocParam; norm_num),
        hpsi_eq rho1Param (by unfold rho1Param rho5Param s1Param s5Param rLocParam; norm_num),
        hpsi_eq rho4Param (by unfold rho4Param rho5Param s4Param s5Param rLocParam; norm_num),
        hpsi_eq rho5Param le_rfl]
      exact clean_four_ball_closure hP (hF_in_P g hg) hct.2 F_all hF_all_P
        (fun h hhP ⟨z, hzR, hzB⟩ => hcover_R5 h hhP ⟨z, hzR, Metric.ball_subset_ball (by linarith) (hball5_sub hzB)⟩)
    · rw [Set.indicator_of_notMem ht]; exact bot_le
  calc volume (cleanSet g k)
      = ∫⁻ t : ℝ, Set.indicator (cleanSet g k) (fun _ => ENNReal.ofReal 1) t := by
        rw [lintegral_indicator (hmClean g hg k), setLIntegral_const, ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ t : ℝ, (c0_coeff * (∫⁻ x : E, ψ rho0Param g k x t) +
          c1_coeff * (∫⁻ x : E, ψ rho1Param g k x t) +
          c4_coeff * (∫⁻ x : E, ψ rho4Param g k x t) +
          c5_coeff * (∫⁻ x : E, ψ rho5Param g k x t)) := lintegral_mono hinner
    _ = _ := by
        have hm0 : Measurable (fun t : ℝ => ∫⁻ x : E, ψ rho0Param g k x t) :=
          ((hmψ rho0Param g hg k).comp measurable_swap).lintegral_prod_right'
        have hm1 : Measurable (fun t : ℝ => ∫⁻ x : E, ψ rho1Param g k x t) :=
          ((hmψ rho1Param g hg k).comp measurable_swap).lintegral_prod_right'
        have hm4 : Measurable (fun t : ℝ => ∫⁻ x : E, ψ rho4Param g k x t) :=
          ((hmψ rho4Param g hg k).comp measurable_swap).lintegral_prod_right'
        have hm5 : Measurable (fun t : ℝ => ∫⁻ x : E, ψ rho5Param g k x t) :=
          ((hmψ rho5Param g hg k).comp measurable_swap).lintegral_prod_right'
        have hm01 : Measurable (fun t : ℝ => c0_coeff * (∫⁻ x : E, ψ rho0Param g k x t) +
            c1_coeff * (∫⁻ x : E, ψ rho1Param g k x t)) :=
          (hm0.const_mul c0_coeff).add (hm1.const_mul c1_coeff)
        have hm014 : Measurable (fun t : ℝ => (c0_coeff * (∫⁻ x : E, ψ rho0Param g k x t) +
            c1_coeff * (∫⁻ x : E, ψ rho1Param g k x t)) + c4_coeff * (∫⁻ x : E, ψ rho4Param g k x t)) :=
          hm01.add (hm4.const_mul c4_coeff)
        rw [lintegral_add_left hm014, lintegral_add_left hm01,
          lintegral_add_left (hm0.const_mul c0_coeff),
          lintegral_const_mul _ hm0, lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm4, lintegral_const_mul _ hm5]

private noncomputable def cTotRat : ℝ :=
  w0Rat * 5 / s0Param ^ 2 + w1Rat * 5 / s1Param ^ 2 +
    w4Rat * 5 / s4Param ^ 2 + w5Rat * 41 / s5Param ^ 2

private lemma cTotRat_gt_one : 1 < cTotRat := by
  unfold cTotRat w0Rat w1Rat w4Rat w5Rat dS0Rat dS1Rat dS4Rat dS5Rat
    s0Param s1Param s4Param s5Param; norm_num

private lemma bCert_eq_cTot :
    bCert = ((617055 / 100000 : ℝ) * (π * rLocParam ^ 2)) / ((8 / 3 : ℝ) * cTotRat) := by
  unfold bCert cTotRat; ring

private lemma cTot_coeff_eq :
    ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2)) * ENNReal.ofReal ((5 : ℝ) * π) +
    ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2)) * ENNReal.ofReal ((5 : ℝ) * π) +
    ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2)) * ENNReal.ofReal ((5 : ℝ) * π) +
    ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2)) * ENNReal.ofReal ((41 : ℝ) * π) =
    ENNReal.ofReal (cTotRat / (π * rLocParam ^ 2)) := by
  have hw0p : 0 < w0Rat := by unfold w0Rat dS0Rat; norm_num
  have hw1p : 0 < w1Rat := by unfold w1Rat dS1Rat; norm_num
  have hw4p : 0 < w4Rat := by unfold w4Rat dS4Rat; norm_num
  have hw5p : 0 < w5Rat := by unfold w5Rat dS5Rat; norm_num
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho5_pos : 0 < rho5Param := by unfold rho5Param s5Param rLocParam; norm_num
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold cTotRat rho0Param rho1Param rho4Param rho5Param
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hr : rLocParam ≠ 0 := by unfold rLocParam; norm_num
  have hs0 : s0Param ≠ 0 := by unfold s0Param; norm_num
  have hs1 : s1Param ≠ 0 := by unfold s1Param; norm_num
  have hs4 : s4Param ≠ 0 := by unfold s4Param; norm_num
  have hs5 : s5Param ≠ 0 := by unfold s5Param; norm_num
  field_simp [hpi, hr, hs0, hs1, hs4, hs5]

private lemma packing_clean_len_sum_ge [DecidableEq (E × (E ≃ₗᵢ[ℝ] E))]
    {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    (F_all F_in F_shell : Finset (E × (E ≃ₗᵢ[ℝ] E)))
    (hF_all_P : ∀ g ∈ F_all, g ∈ P) (hF_in_P : ∀ g ∈ F_in, g ∈ P)
    (hF_all_card_eq : F_all.card = F_in.card + F_shell.card)
    (cleanSet : (E × (E ≃ₗᵢ[ℝ] E)) → Fin 6 → Set ℝ)
    (hclean_eq_fin : ∀ g ∈ F_in, ∀ k : Fin 6,
      cleanSet g k = Set.Icc tTrimParam (2 * √2 - tTrimParam) \
        ⋃ h ∈ F_all.erase g, ⋃ i : Fin 4,
          { t ∈ Set.Icc tTrimParam (2 * √2 - tTrimParam) |
            ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam }) :
    ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000)) ≤
      (∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) +
        ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam)) := by
  classical
  have hRv_pos : 0 < RvParam := by unfold RvParam; norm_num
  let I_trim : Set ℝ := Set.Icc tTrimParam (2 * √2 - tTrimParam)
  have hper_gk : ∀ g ∈ F_in, ∀ k : Fin 6,
      volume I_trim ≤ volume (cleanSet g k) +
        ∑ h ∈ F_all.erase g, ∑ i : Fin 4,
          volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } := by
    intro g hg k
    let B : Set ℝ := ⋃ h ∈ F_all.erase g, ⋃ i : Fin 4,
      { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam }
    have hsub : I_trim ⊆ cleanSet g k ∪ B := by rw [hclean_eq_fin g hg k]; exact Set.subset_sdiff_union I_trim B
    have hB_le : volume B ≤ ∑ h ∈ F_all.erase g, ∑ i : Fin 4,
        volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } :=
      le_trans (measure_biUnion_finset_le _ _)
        (Finset.sum_le_sum fun h _ => measure_iUnion_fintype_le _ _)
    exact le_trans (le_trans (measure_mono hsub) (measure_union_le _ _)) (add_le_add le_rfl hB_le)
  have hsum_in : ∑ g ∈ F_in, ∑ k : Fin 6, volume I_trim ≤
      (∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) +
      ∑ g ∈ F_in, ∑ h ∈ F_all.erase g, ∑ i : Fin 4, ∑ k : Fin 6,
        volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } := by
    have h1 := Finset.sum_le_sum fun g hg =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun k _ => hper_gk g hg k
    simp_rw [Finset.sum_add_distrib] at h1
    refine le_trans h1 (add_le_add le_rfl (Finset.sum_le_sum fun g _ => ?_))
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun h _ => ?_; rw [Finset.sum_comm]
  have hcontam : ∑ g ∈ F_in, ∑ h ∈ F_all.erase g, ∑ i : Fin 4, ∑ k : Fin 6,
      volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } ≤
      (F_all.card : ℝ≥0∞) * ENNReal.ofReal (192 * RvParam) := by
    have hinner : ∀ g ∈ F_in, ∀ h ∈ F_all.erase g, ∀ i : Fin 4,
        (∑ k : Fin 6,
          volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam }) ≤
        if (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty then
          ENNReal.ofReal (2 * RvParam) else 0 := by
      intro g _ h _ i; split_ifs with hhit
      · exact sum_edge_hit_ball_le g (h.1 + h.2 (tetVert i)) hRv_pos.le (by unfold RvParam tTrimParam; norm_num)
      · have h0 : ∀ k : Fin 6,
            volume { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } = 0 := fun k => by
          have hemp : { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
            intro htI; by_contra hlt; push Not at hlt
            exact hhit ⟨g.1 + g.2 (tetEdgePt k t), ⟨tetEdgePt k t, tetEdgePt_mem_Ktet
              (by linarith [htI.1, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
              (by linarith [htI.2, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)]), rfl⟩,
              by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩
          rw [hemp, measure_empty]
        simp [h0]
    have hswap1 : ∑ g ∈ F_in, ∑ h ∈ F_all.erase g, ∑ i : Fin 4,
        (if (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty then
          ENNReal.ofReal (2 * RvParam) else 0) ≤
        ∑ h ∈ F_all, ∑ i : Fin 4, ∑ g ∈ F_in.filter (fun g =>
          g ≠ h ∧ (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty),
          ENNReal.ofReal (2 * RvParam) := by
      have hlhs : ∀ g ∈ F_in,
          ∑ h ∈ F_all.erase g, ∑ i : Fin 4,
            (if (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty then
              ENNReal.ofReal (2 * RvParam) else 0) =
          ∑ h ∈ F_all, ∑ i : Fin 4,
            (if g ≠ h ∧ (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty then
              ENNReal.ofReal (2 * RvParam) else 0) := by
        intro g _
        have herase : F_all.erase g = F_all.filter (fun h => h ≠ g) := by
          ext h; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
        rw [herase, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hgh : g = h
        · subst hgh; simp
        · simp [Ne.symm hgh, hgh]
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
      refine Finset.sum_le_sum fun h _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.sum_filter (s := F_in)]
    have hmv : ∀ h ∈ F_all, ∀ i : Fin 4,
        (F_in.filter (fun g => g ≠ h ∧
          (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty)).card ≤ 24 := fun h hh i =>
      vertex_neighbors_card_le_24 hP (hF_all_P h hh) _ fun g hg => by
        have hm := Finset.mem_filter.mp hg; exact ⟨hF_in_P g hm.1, hm.2.1, hm.2.2⟩
    calc _ ≤ ∑ g ∈ F_in, ∑ h ∈ F_all.erase g, ∑ i : Fin 4,
            (if (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty then
              ENNReal.ofReal (2 * RvParam) else 0) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun i _ => hinner g hg h hh i
      _ ≤ ∑ h ∈ F_all, ∑ i : Fin 4, ∑ _g ∈ F_in.filter (fun g =>
            g ≠ h ∧ (rigidBody g ∩ Metric.ball (h.1 + h.2 (tetVert i)) RvParam).Nonempty),
            ENNReal.ofReal (2 * RvParam) := hswap1
      _ ≤ ∑ _h ∈ F_all, ∑ _i : Fin 4, (24 : ℝ≥0∞) * ENNReal.ofReal (2 * RvParam) := by
          refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun i _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmv h hh i) bot_le
      _ = (F_all.card : ℝ≥0∞) * ENNReal.ofReal (192 * RvParam) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          have h4 : ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
          have h24 : (24 : ℝ≥0∞) = ENNReal.ofReal 24 := by norm_num
          rw [h4, h24, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hI_len : ENNReal.ofReal (617055 / 100000 + 192 * RvParam) ≤ (6 : ℝ≥0∞) * volume I_trim := by
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    dsimp only [I_trim]; rw [Real.volume_Icc, h6, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    unfold tTrimParam RvParam; linarith [sqrt_two_gt]
  have hL_tot : ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000)) +
      ENNReal.ofReal ((F_in.card : ℝ) * (192 * RvParam)) ≤ ∑ g ∈ F_in, ∑ k : Fin 6, volume I_trim := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hlhs : ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000) + (F_in.card : ℝ) * (192 * RvParam)) =
        (F_in.card : ℝ≥0∞) * ENNReal.ofReal (617055 / 100000 + 192 * RvParam) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    rw [hlhs, show ∑ g ∈ F_in, ∑ _k : Fin 6, volume I_trim = (F_in.card : ℝ≥0∞) * ((6 : ℝ≥0∞) * volume I_trim) by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
    exact mul_le_mul_of_nonneg_left hI_len bot_le
  have hcontam_split : (F_all.card : ℝ≥0∞) * ENNReal.ofReal (192 * RvParam) =
      ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam)) +
      ENNReal.ofReal ((F_in.card : ℝ) * (192 * RvParam)) := by
    rw [hF_all_card_eq, Nat.cast_add, add_mul, add_comm]
    congr 1 <;> rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hineq : ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000)) +
      ENNReal.ofReal ((F_in.card : ℝ) * (192 * RvParam)) ≤
      ((∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) +
        ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam))) +
      ENNReal.ofReal ((F_in.card : ℝ) * (192 * RvParam)) :=
    calc _ ≤ ∑ g ∈ F_in, ∑ k : Fin 6, volume I_trim := hL_tot
      _ ≤ (∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) +
            (F_all.card : ℝ≥0∞) * ENNReal.ofReal (192 * RvParam) :=
          le_trans hsum_in (add_le_add le_rfl hcontam)
      _ = _ := by rw [hcontam_split, add_assoc]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hineq


theorem packing_ball_density_le {P : Set (E × (E ≃ₗᵢ[ℝ] E))} (hP : Packing P)
    {R : ℝ} (hR : 40 ≤ R) :
    volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R) ≤
      ENNReal.ofReal (1 / (1 + bCert) + 1500 / R) := by
  classical
  have hR_pos : 0 < R := by linarith
  have hrho0_pos : 0 < rho0Param := by unfold rho0Param s0Param rLocParam; norm_num
  have hrho1_pos : 0 < rho1Param := by unfold rho1Param s1Param rLocParam; norm_num
  have hrho4_pos : 0 < rho4Param := by unfold rho4Param s4Param rLocParam; norm_num
  have hrho5_pos : 0 < rho5Param := by unfold rho5Param s5Param rLocParam; norm_num
  have hRv_pos : 0 < RvParam := by unfold RvParam; norm_num
  have hfin_all := packing_ball_finite hP (by linarith : 0 < R + 6)
  let F_all : Finset (E × (E ≃ₗᵢ[ℝ] E)) := hfin_all.toFinset
  let F_in : Finset (E × (E ≃ₗᵢ[ℝ] E)) := F_all.filter (fun g => ‖g.1‖ ≤ R - 5)
  let F_shell : Finset (E × (E ≃ₗᵢ[ℝ] E)) := F_all.filter (fun g => ¬ (‖g.1‖ ≤ R - 5))
  have hF_all_P : ∀ g ∈ F_all, g ∈ P := fun g hg => (hfin_all.mem_toFinset.mp hg).1
  have hF_in_P : ∀ g ∈ F_in, g ∈ P := fun g hg => hF_all_P g (Finset.mem_filter.mp hg).1
  have hF_all_card_eq : F_all.card = F_in.card + F_shell.card := by
    simpa [F_in, F_shell] using (Finset.card_filter_add_card_filter_not (s := F_all) (p := fun g => ‖g.1‖ ≤ R - 5)).symm
  have hshell_le : (F_shell.card : ℝ) ≤ 350 * R ^ 2 := by
    refine packing_shell_card_le hP hR F_shell fun g hg => ?_
    have hm := Finset.mem_filter.mp hg
    have hgAll := hfin_all.mem_toFinset.mp hm.1
    refine ⟨hgAll.1, by linarith [not_le.mp hm.2], ?_⟩
    rcases hgAll.2 with ⟨z, hzR, hzB⟩
    have hzg : ‖z - g.1‖ ≤ √3 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using rigidBody_subset_closedBall_sqrt3 g hzR
    have hz0 : ‖z‖ < R + 6 := by simpa [Metric.mem_ball, dist_zero_right] using hzB
    have htri : ‖g.1‖ ≤ ‖z - g.1‖ + ‖z‖ := by
      have : g.1 = z - (z - g.1) := by abel
      calc ‖g.1‖ = ‖z - (z - g.1)‖ := by rw [← this]
        _ ≤ ‖z‖ + ‖z - g.1‖ := norm_sub_le _ _
        _ = ‖z - g.1‖ + ‖z‖ := add_comm _ _
    linarith [sqrt_three_lt]
  have hcover_R5 : ∀ g ∈ P, (rigidBody g ∩ Metric.ball (0 : E) (R + 5)).Nonempty → g ∈ F_all := by
    intro g hgP ⟨z, hzR, hzB⟩
    exact hfin_all.mem_toFinset.mpr ⟨hgP, ⟨z, hzR, Metric.ball_subset_ball (by linarith) hzB⟩⟩
  let U_R : Set E := (⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R
  let E_R : Set E := Metric.ball (0 : E) R \ ⋃ g ∈ P, rigidBody g
  have hU_eq_fin : U_R = (⋃ g ∈ F_all, rigidBody g) ∩ Metric.ball (0 : E) R := by
    ext x; simp only [U_R, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨g, hgP, hxg⟩, hxB⟩
      exact ⟨⟨g, hcover_R5 g hgP ⟨x, hxg, Metric.ball_subset_ball (by linarith) hxB⟩, hxg⟩, hxB⟩
    · rintro ⟨⟨g, hgF, hxg⟩, hxB⟩
      exact ⟨⟨g, hF_all_P g hgF, hxg⟩, hxB⟩
  have hmU : MeasurableSet U_R := by
    rw [hU_eq_fin]
    exact (Finset.measurableSet_biUnion F_all fun g _ => measurableSet_rigidBody g).inter
      Metric.isOpen_ball.measurableSet
  have hmE : MeasurableSet E_R := by
    have heq : E_R = Metric.ball (0 : E) R \ U_R := by ext x; simp [E_R, U_R]
    rw [heq]; exact Metric.isOpen_ball.measurableSet.diff hmU
  have hpart : volume U_R + volume E_R = volume (Metric.ball (0 : E) R) := by
    have hunion : U_R ∪ E_R = Metric.ball (0 : E) R := by
      ext x; simp only [U_R, E_R, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint U_R E_R := Set.disjoint_left.mpr fun x h1 h2 => h2.2 h1.1
    rw [← measure_union hdisj hmE, hunion]
  have hU_vol_le : volume U_R ≤ ENNReal.ofReal (((F_in.card : ℝ) + (F_shell.card : ℝ)) * (8 / 3)) := by
    have hsub : U_R ⊆ ⋃ g ∈ F_all, rigidBody g := by rw [hU_eq_fin]; exact Set.inter_subset_left
    calc volume U_R
        ≤ volume (⋃ g ∈ F_all, rigidBody g) := measure_mono hsub
      _ ≤ ∑ g ∈ F_all, volume (rigidBody g) := measure_biUnion_finset_le F_all _
      _ = ∑ _g ∈ F_all, ENNReal.ofReal (8 / 3) := Finset.sum_congr rfl fun g _ => volume_rigidBody g
      _ = (F_all.card : ℝ≥0∞) * ENNReal.ofReal (8 / 3) := by simp
      _ = ENNReal.ofReal (((F_in.card : ℝ) + (F_shell.card : ℝ)) * (8 / 3)) := by
          rw [hF_all_card_eq, Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
  let I_trim : Set ℝ := Set.Icc tTrimParam (2 * √2 - tTrimParam)
  let cleanSet (g : E × (E ≃ₗᵢ[ℝ] E)) (k : Fin 6) : Set ℝ := { t ∈ I_trim | isCleanEdgePt P g k t }
  have hclean_eq_fin : ∀ g ∈ F_in, ∀ k : Fin 6,
      cleanSet g k = I_trim \ ⋃ h ∈ F_all.erase g, ⋃ i : Fin 4,
        { t ∈ I_trim | ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ < RvParam } := by
    intro g hg k
    have hg_norm : ‖g.1‖ ≤ R - 5 := (Finset.mem_filter.mp hg).2
    ext t; simp only [cleanSet, isCleanEdgePt, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      exists_prop, not_exists, not_and, not_lt, Finset.mem_erase]
    constructor
    · rintro ⟨htI, _, hcl⟩; exact ⟨htI, fun h ⟨hne, hhF⟩ i _ => hcl h (hF_all_P h hhF) hne i⟩
    · rintro ⟨htI, hcl⟩
      refine ⟨htI, htI, fun h hhP hne i => ?_⟩
      by_contra hlt; push Not at hlt
      have hv_in_h : h.1 + h.2 (tetVert i) ∈ rigidBody h := ⟨tetVert i, tetVert_mem_Ktet i, rfl⟩
      have hp_norm : ‖g.1 + g.2 (tetEdgePt k t)‖ ≤ R - 3 := by
        have hx0K : tetEdgePt k t ∈ Ktet := tetEdgePt_mem_Ktet
          (by linarith [htI.1, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
          (by linarith [htI.2, (by unfold tTrimParam; norm_num : (0 : ℝ) < tTrimParam)])
        have h1 : ‖g.2 (tetEdgePt k t)‖ ≤ √3 := by
          rw [g.2.norm_map]; simpa [Metric.mem_closedBall, dist_zero_right] using Ktet_subset_closedBall_sqrt3 hx0K
        linarith [norm_add_le g.1 (g.2 (tetEdgePt k t)), sqrt_three_lt]
      have hv_ball : h.1 + h.2 (tetVert i) ∈ Metric.ball (0 : E) (R + 5) := by
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖h.1 + h.2 (tetVert i)‖ ≤ ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ +
            ‖g.1 + g.2 (tetEdgePt k t)‖ := by
          have : h.1 + h.2 (tetVert i) = (g.1 + g.2 (tetEdgePt k t)) -
              ((g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))) := by abel
          calc ‖h.1 + h.2 (tetVert i)‖ = ‖_‖ := by rw [← this]
            _ ≤ ‖g.1 + g.2 (tetEdgePt k t)‖ + ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        unfold RvParam at hlt; linarith
      have hhF : h ∈ F_all := hcover_R5 h hhP ⟨h.1 + h.2 (tetVert i), hv_in_h, hv_ball⟩
      linarith [hcl h ⟨hne, hhF⟩ i htI]
  have hmClean : ∀ g ∈ F_in, ∀ k : Fin 6, MeasurableSet (cleanSet g k) := by
    intro g hg k
    rw [hclean_eq_fin g hg k]
    refine measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun h _ => MeasurableSet.iUnion fun i => ?_)
    have hc : Continuous (fun t : ℝ => ‖(g.1 + g.2 (tetEdgePt k t)) - (h.1 + h.2 (tetVert i))‖) := by
      refine continuous_norm.comp ((continuous_const.add (g.2.continuous.comp ?_)).sub continuous_const)
      unfold tetEdgePt
      exact continuous_const.add ((continuous_id.div_const (2 * √2)).smul continuous_const)
    exact measurableSet_Icc.inter (isOpen_lt hc continuous_const).measurableSet
  have hclean_len_sum :
      ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000)) ≤
      (∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) +
        ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam)) :=
    packing_clean_len_sum_ge hP F_all F_in F_shell hF_all_P hF_in_P hF_all_card_eq cleanSet hclean_eq_fin
  let c0_coeff : ℝ≥0∞ := ENNReal.ofReal (w0Rat / (π ^ 2 * rho0Param ^ 2))
  let c1_coeff : ℝ≥0∞ := ENNReal.ofReal (w1Rat / (π ^ 2 * rho1Param ^ 2))
  let c4_coeff : ℝ≥0∞ := ENNReal.ofReal (w4Rat / (π ^ 2 * rho4Param ^ 2))
  let c5_coeff : ℝ≥0∞ := ENNReal.ofReal (w5Rat / (π ^ 2 * rho5Param ^ 2))
  let ψ (ρ : ℝ) (g : E × (E ≃ₗᵢ[ℝ] E)) (k : Fin 6) (x : E) (t : ℝ) : ℝ≥0∞ :=
    Set.indicator { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k }
      (fun q => dccWeight (g.1 + g.2 (tetEdgePt k q.2)) ρ q.1) (x, t)
  have hmψ : ∀ (ρ : ℝ) (g : E × (E ≃ₗᵢ[ℝ] E)) (_hg : g ∈ F_in) (k : Fin 6),
      Measurable (fun q : E × ℝ => ψ ρ g k q.1 q.2) := by
    intro ρ g hg k
    have hmSet : MeasurableSet { q : E × ℝ | q.1 ∈ E_R ∧ q.2 ∈ cleanSet g k } :=
      (hmE.preimage measurable_fst).inter ((hmClean g hg k).preimage measurable_snd)
    refine Measurable.indicator ?_ hmSet
    have hc_pt : Continuous (fun q : E × ℝ => q.1 - (g.1 + g.2 (tetEdgePt k q.2))) := by
      refine continuous_fst.sub (continuous_const.add (g.2.continuous.comp ?_))
      unfold tetEdgePt
      exact continuous_const.add ((continuous_snd.div_const (2 * √2)).smul continuous_const)
    have hmBall : MeasurableSet { q : E × ℝ | ‖q.1 - (g.1 + g.2 (tetEdgePt k q.2))‖ < ρ } :=
      (isOpen_lt (continuous_norm.comp hc_pt) continuous_const).measurableSet
    have heq : (fun q : E × ℝ => dccWeight (g.1 + g.2 (tetEdgePt k q.2)) ρ q.1) =
        Set.indicator { q : E × ℝ | ‖q.1 - (g.1 + g.2 (tetEdgePt k q.2))‖ < ρ }
          (fun q => ENNReal.ofReal ((Real.sqrt (ρ ^ 2 - ‖q.1 - (g.1 + g.2 (tetEdgePt k q.2))‖ ^ 2))⁻¹)) := by
      ext q; unfold dccWeight
      by_cases hq : ‖q.1 - (g.1 + g.2 (tetEdgePt k q.2))‖ < ρ
      · rw [Set.indicator_of_mem (show q.1 ∈ Metric.ball (g.1 + g.2 (tetEdgePt k q.2)) ρ by
            simpa [Metric.mem_ball, dist_eq_norm] using hq), Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem (show q.1 ∉ Metric.ball (g.1 + g.2 (tetEdgePt k q.2)) ρ by
            simpa [Metric.mem_ball, dist_eq_norm] using hq), Set.indicator_of_notMem hq]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp hc_pt).pow 2))).measurable.inv)).indicator hmBall
  have hton_lb :
      ∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k) ≤
      c0_coeff * (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho0Param g k x t) +
      c1_coeff * (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho1Param g k x t) +
      c4_coeff * (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho4Param g k x t) +
      c5_coeff * (∑ g ∈ F_in, ∑ k : Fin 6, ∫⁻ t : ℝ, ∫⁻ x : E, ψ rho5Param g k x t) :=
    packing_tonelli_lb hP hR F_all F_in hF_all_P hcover_R5 hF_in_P
      (fun g hg => (Finset.mem_filter.mp hg).2) E_R rfl hmE cleanSet
      (fun _ _ _ _ ht => ht) hmClean ψ (fun _ _ _ _ _ => rfl) hmψ
  have hton_ub := packing_tonelli_ub F_in E_R hmE cleanSet hF_in_P
    (fun _ _ _ _ ht => ht) ψ (fun _ _ _ _ _ => rfl) hmψ
  have hub0 := hton_ub rho0Param 5 hrho0_pos (by unfold rho0Param s0Param rLocParam tTrimParam; norm_num)
    (fun x G hG => clean_point_mult_s0_le_five hP x G hG)
  have hub1 := hton_ub rho1Param 5 hrho1_pos (by unfold rho1Param s1Param rLocParam tTrimParam; norm_num)
    (fun x G hG => clean_point_mult_s1_le_five hP x G hG)
  have hub4 := hton_ub rho4Param 5 hrho4_pos (by unfold rho4Param s4Param rLocParam tTrimParam; norm_num)
    (fun x G hG => clean_point_mult_s4_le_five hP x G hG)
  have hub5 := hton_ub rho5Param 41 hrho5_pos (by unfold rho5Param s5Param rLocParam tTrimParam; norm_num)
    (fun x G hG => clean_point_mult_s5_le_41 hP x G hG)
  have hCtot_pos : 0 < cTotRat := lt_trans zero_lt_one cTotRat_gt_one
  have hvoid_comb :
      ENNReal.ofReal ((F_in.card : ℝ) * (617055 / 100000)) ≤
      ENNReal.ofReal (cTotRat / (π * rLocParam ^ 2)) * volume E_R +
        ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam)) := by
    have hstep :
        (∑ g ∈ F_in, ∑ k : Fin 6, volume (cleanSet g k)) ≤
        ENNReal.ofReal (cTotRat / (π * rLocParam ^ 2)) * volume E_R := by
      calc _ ≤ c0_coeff * (ENNReal.ofReal ((5 : ℝ) * π) * volume E_R) +
               c1_coeff * (ENNReal.ofReal ((5 : ℝ) * π) * volume E_R) +
               c4_coeff * (ENNReal.ofReal ((5 : ℝ) * π) * volume E_R) +
               c5_coeff * (ENNReal.ofReal ((41 : ℝ) * π) * volume E_R) :=
            le_trans hton_lb (add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hub0 bot_le) (mul_le_mul_of_nonneg_left hub1 bot_le))
              (mul_le_mul_of_nonneg_left hub4 bot_le)) (mul_le_mul_of_nonneg_left hub5 bot_le))
        _ = (c0_coeff * ENNReal.ofReal ((5 : ℝ) * π) + c1_coeff * ENNReal.ofReal ((5 : ℝ) * π) +
             c4_coeff * ENNReal.ofReal ((5 : ℝ) * π) + c5_coeff * ENNReal.ofReal ((41 : ℝ) * π)) * volume E_R := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← add_mul]
        _ = ENNReal.ofReal (cTotRat / (π * rLocParam ^ 2)) * volume E_R := by rw [cTot_coeff_eq]
    exact le_trans hclean_len_sum (add_le_add hstep le_rfl)
  have hB_vol : volume (Metric.ball (0 : E) R) = ENNReal.ofReal (4 * π / 3 * R ^ 3) :=
    volume_ball_E (0 : E) hR_pos.le
  have hB_ne_top : volume (Metric.ball (0 : E) R) ≠ ⊤ := by rw [hB_vol]; exact ENNReal.ofReal_ne_top
  have hU_ne_top : volume U_R ≠ ⊤ := ne_top_of_le_ne_top hB_ne_top (measure_mono Set.inter_subset_right)
  have hE_ne_top : volume E_R ≠ ⊤ := ne_top_of_le_ne_top hB_ne_top (measure_mono Set.sdiff_subset)
  set V_U : ℝ := (volume U_R).toReal
  set V_E : ℝ := (volume E_R).toReal
  set V_B : ℝ := 4 * π / 3 * R ^ 3
  have hVB_pos : 0 < V_B := by positivity
  have hpartR : V_U + V_E = V_B := by
    have := congr_arg ENNReal.toReal hpart
    rw [ENNReal.toReal_add hU_ne_top hE_ne_top, hB_vol, ENNReal.toReal_ofReal hVB_pos.le] at this
    exact this
  have hU_R : V_U ≤ ((F_in.card : ℝ) + (F_shell.card : ℝ)) * (8 / 3) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_vol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hvoid_R : (F_in.card : ℝ) * (617055 / 100000) ≤
      (cTotRat / (π * rLocParam ^ 2)) * V_E + (F_shell.card : ℝ) * (192 * RvParam) := by
    have htop : ENNReal.ofReal (cTotRat / (π * rLocParam ^ 2)) * volume E_R +
        ENNReal.ofReal ((F_shell.card : ℝ) * (192 * RvParam)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne_top, ENNReal.ofReal_ne_top⟩
    have h := ENNReal.toReal_mono htop hvoid_comb
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne_top)
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hratio_R : V_U / V_B ≤ 1 / (1 + bCert) + 1500 / R :=
    packing_ball_density_algebra hR cTotRat_gt_one bCert_eq_cTot hshell_le hpartR hU_R hvoid_R
  have hU_eq : volume U_R = ENNReal.ofReal V_U := (ENNReal.ofReal_toReal hU_ne_top).symm
  rw [hU_eq, hB_vol, ← ENNReal.ofReal_div_of_pos hVB_pos]
  exact ENNReal.ofReal_le_ofReal hratio_R

theorem upper_bound_proof : c102a ≤ (24999999999999 : ℝ≥0∞) / 25000000000000 := by
  unfold c102a
  refine iSup_le fun P => iSup_le fun hP => ?_
  unfold upperDensity
  have hle_b : limsup (fun R : ℝ =>
      volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) /
      volume (Metric.ball (0 : E) R)) atTop ≤ ENNReal.ofReal (1 / (1 + bCert)) := by
    have hev : ∀ᶠ R : ℝ in atTop,
        volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R) ≤
        ENNReal.ofReal (1 / (1 + bCert) + 1500 / R) :=
      eventually_atTop.mpr ⟨40, fun R hR => packing_ball_density_le hP hR⟩
    have hlim_rhs : Tendsto (fun R : ℝ => ENNReal.ofReal (1 / (1 + bCert) + 1500 / R))
        atTop (nhds (ENNReal.ofReal (1 / (1 + bCert)))) := by
      have h0 : Tendsto (fun R : ℝ => (1500 : ℝ) / R) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Tendsto (fun R : ℝ => 1 / (1 + bCert) + 1500 / R) atTop (nhds (1 / (1 + bCert) + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at hadd
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    calc limsup (fun R : ℝ =>
            volume ((⋃ g ∈ P, rigidBody g) ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R)) atTop
        ≤ limsup (fun R : ℝ => ENNReal.ofReal (1 / (1 + bCert) + 1500 / R)) atTop :=
          limsup_le_limsup hev
      _ = ENNReal.ofReal (1 / (1 + bCert)) := hlim_rhs.limsup_eq
  refine le_trans hle_b ?_
  have htarget : ENNReal.ofReal ((24999999999999 : ℝ) / 25000000000000) = (24999999999999 : ℝ≥0∞) / 25000000000000 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [← htarget]
  exact ENNReal.ofReal_le_ofReal one_div_one_add_bCert_le

end TetrahedronPacking
