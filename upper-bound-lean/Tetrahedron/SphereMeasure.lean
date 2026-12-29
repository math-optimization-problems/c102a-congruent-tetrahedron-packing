module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Tetrahedron.TrigBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod


@[expose] public section

namespace TetrahedronPacking

open Real MeasureTheory Filter
open scoped ENNReal BigOperators Pointwise


noncomputable def cross3 (u v : E) : E :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma inner_E_eq (u v : E) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_E_eq (u : E) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma cross3_orthogonal_left (u v : E) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_E_eq]; simp [cross3]; ring

lemma cross3_orthogonal_right (u v : E) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_E_eq]; simp [cross3]; ring

lemma cross3_norm_sq (u v : E) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_E_eq, norm_sq_E_eq, norm_sq_E_eq, inner_E_eq]
  simp [cross3]; ring

noncomputable def isometryOfFrame (e0 e1 e2 : E)
    (hn0 : ‖e0‖ = 1) (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) :
    E ≃ₗᵢ[ℝ] E := by
  let g : E →ₗ[ℝ] E :=
    { toFun := fun y => y 0 • e0 + y 1 • e1 + y 2 • e2
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hg_norm : ∀ y : E, ‖g y‖ = ‖y‖ := by
    intro y
    have hsq : ‖g y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
      have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
      have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm]; exact h02
      have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
      have h00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, hn0]; norm_num
      have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
      have h22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2]; norm_num
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, h00, h11, h22, h01, h02, h12, h10, h20, h21, mul_zero, mul_one,
        add_zero, zero_add]
      rw [norm_sq_E_eq]; ring
    nlinarith [norm_nonneg (g y), norm_nonneg y]
  let hli : E →ₗᵢ[ℝ] E := ⟨g, hg_norm⟩
  exact (hli.toLinearIsometryEquiv rfl).symm

lemma isometryOfFrame_symm_apply (e0 e1 e2 : E)
    (hn0 : ‖e0‖ = 1) (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) (y : E) :
    (isometryOfFrame e0 e1 e2 hn0 hn1 hn2 h01 h02 h12).symm y =
      y 0 • e0 + y 1 • e1 + y 2 • e2 := rfl

lemma isometryOfFrame_apply_coords (e0 e1 e2 : E)
    (hn0 : ‖e0‖ = 1) (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) (x : E) :
    let R := isometryOfFrame e0 e1 e2 hn0 hn1 hn2 h01 h02 h12
    (R x) 0 = inner ℝ x e0 ∧ (R x) 1 = inner ℝ x e1 ∧ (R x) 2 = inner ℝ x e2 := by
  intro R
  have hx : x = (R x) 0 • e0 + (R x) 1 • e1 + (R x) 2 • e2 := by
    have := R.symm_apply_apply x
    rw [isometryOfFrame_symm_apply] at this
    exact this.symm
  have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
  have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm]; exact h02
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [hx]
    simp [inner_add_left, inner_smul_left, h10, h20, hn0]
  · conv_rhs => rw [hx]
    simp [inner_add_left, inner_smul_left, h01, h21, hn1]
  · conv_rhs => rw [hx]
    simp [inner_add_left, inner_smul_left, h02, h12, hn2]

lemma exists_isometry_map_unit_to_e2 (n : E) (hn : ‖n‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R n = !₂[0, 0, 1] := by
  let e2 : E := !₂[0, 0, 1]
  have he2 : ‖e2‖ = 1 := by
    have h : ‖e2‖ ^ 2 = 1 := by rw [norm_sq_E_eq]; simp [e2]
    nlinarith [norm_nonneg e2]
  by_cases hne : n = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp [hne, e2]⟩
  · let w : E := n - e2
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let c : ℝ := 2 / ‖w‖ ^ 2
    let f : E →ₗ[ℝ] E :=
      { toFun := fun x => x - (c * inner ℝ x w) • w
        map_add' := fun x y => by simp only [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun r x => by
          simp only [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring }
    have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        have hww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
        have hwx : inner ℝ w x = inner ℝ x w := real_inner_comm x w
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, hww, hwx]
        dsimp only [c]; field_simp [ne_of_gt hw_pos]; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let hli : E →ₗᵢ[ℝ] E := ⟨f, hf_norm⟩
    let R : E ≃ₗᵢ[ℝ] E := hli.toLinearIsometryEquiv rfl
    refine ⟨R, ?_⟩
    change n - (c * inner ℝ n w) • w = e2
    have hnw : 2 * inner ℝ n w = ‖w‖ ^ 2 := by
      have h1 : ‖w‖ ^ 2 = inner ℝ (n - e2) (n - e2) := (real_inner_self_eq_norm_sq w).symm
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hn, he2, real_inner_comm n e2] at h1
      have h2 : inner ℝ n w = inner ℝ n n - inner ℝ n e2 := by dsimp only [w]; rw [inner_sub_right]
      rw [real_inner_self_eq_norm_sq, hn] at h2
      linarith
    have hc : c * inner ℝ n w = 1 := by
      dsimp only [c]; field_simp [ne_of_gt hw_pos]; linarith
    rw [hc, one_smul]; dsimp only [w]; abel


noncomputable def equivEProd : E ≃ᵐ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := !₂[p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, c⟩; rfl
  measurable_toFun := by
    have h0 : Measurable (fun x : E => x 0) := (PiLp.continuous_apply 2 _ 0).measurable
    have h1 : Measurable (fun x : E => x 1) := (PiLp.continuous_apply 2 _ 1).measurable
    have h2 : Measurable (fun x : E => x 2) := (PiLp.continuous_apply 2 _ 2).measurable
    exact (h0.prodMk h1).prodMk h2
  measurable_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd

lemma volume_preserving_equivEProd : MeasurePreserving equivEProd volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving (Prod.swap : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) :=
    MeasureTheory.Measure.measurePreserving_swap
  have h4a : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h4b : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have h4 : MeasurePreserving (fun g : Fin 2 → ℝ => (g 0, g 1)) volume volume := by
    have hc := ((MeasurePreserving.id (volume : Measure ℝ)).prod h4b).comp h4a
    convert hc using 1; funext g; exact Prod.ext rfl rfl
  have h5 := (h4.prod (MeasurePreserving.id (volume : Measure ℝ))).comp (h3.comp (h2.comp h1))
  convert h5 using 1; funext x; rfl

private lemma measurable_vec3 {α : Type*} [MeasurableSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Measurable f0) (h1 : Measurable f1) (h2 : Measurable f2) :
    Measurable (fun a => (!₂[f0 a, f1 a, f2 a] : E)) :=
  equivEProd.symm.measurable.comp ((h0.prodMk h1).prodMk h2)

lemma lintegral_E_eq_prod (f : E → ℝ≥0∞) :
    ∫⁻ x : E, f x = ∫⁻ p : (ℝ × ℝ) × ℝ, f !₂[p.1.1, p.1.2, p.2] := by
  have hsymm : MeasurePreserving equivEProd.symm volume volume :=
    volume_preserving_equivEProd.symm equivEProd
  simpa [equivEProd] using (hsymm.lintegral_comp_emb equivEProd.symm.measurableEmbedding f).symm


def unitCone (A : Set E) : Set E :=
  { y : E | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ (‖y‖⁻¹ • y) ∈ A }

noncomputable def sigma (A : Set E) : ℝ :=
  (volume (unitCone A)).toReal / (4 * π / 3)

lemma volume_unit_ball_E : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal (4 * π / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  congr 1; ring

theorem volume_ball_E (c : E) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have htr : Metric.ball c r = (fun y : E => (-c) + y) ⁻¹' Metric.ball (0 : E) r := by
      ext y; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
      have : -c + y = y - c := by abel
      rw [this]
    have hsc : Metric.ball (0 : E) r = r • Metric.ball (0 : E) 1 := by
      ext y; simp only [Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hy
        refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ (ne_of_gt hr_pos) y⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_lt_iff₀ hr_pos]
        simpa using hy
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith
    rw [htr, measure_preimage_add, hsc, Measure.addHaar_smul volume r,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr_pos 3), volume_unit_ball_E,
      ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 3)]
    congr 1; ring

lemma unitCone_subset_ball (A : Set E) : unitCone A ⊆ Metric.ball (0 : E) 1 := by
  intro y hy; rw [Metric.mem_ball, dist_zero_right]; exact hy.2.1

lemma volume_unitCone_ne_top (A : Set E) : volume (unitCone A) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_unit_ball_E]; exact ENNReal.ofReal_ne_top)
    (measure_mono (unitCone_subset_ball A))

lemma measurableSet_unitCone {A : Set E} (hA : MeasurableSet A) : MeasurableSet (unitCone A) := by
  have hnorm : Measurable (fun y : E => ‖y‖) := continuous_norm.measurable
  have hunit : Measurable (fun y : E => ‖y‖⁻¹ • y) := (hnorm.inv).smul measurable_id
  have heq : unitCone A =
      ({y : E | 0 < ‖y‖} ∩ {y : E | ‖y‖ < 1}) ∩ (fun y : E => ‖y‖⁻¹ • y) ⁻¹' A := by
    ext y; simp [unitCone, and_assoc]
  rw [heq]
  exact ((measurableSet_lt measurable_const hnorm).inter
    (measurableSet_lt hnorm measurable_const)).inter (hA.preimage hunit)

lemma sigma_nonneg (A : Set E) : 0 ≤ sigma A := by
  unfold sigma; exact div_nonneg ENNReal.toReal_nonneg (by positivity)

lemma sigma_le_one (A : Set E) : sigma A ≤ 1 := by
  unfold sigma
  have hpi : 0 < 4 * π / 3 := by positivity
  rw [div_le_one hpi]
  have hto := ENNReal.toReal_mono (by rw [volume_unit_ball_E]; exact ENNReal.ofReal_ne_top)
    (measure_mono (unitCone_subset_ball A))
  rwa [volume_unit_ball_E, ENNReal.toReal_ofReal hpi.le] at hto

lemma sigma_univ : sigma Set.univ = 1 := by
  unfold sigma
  have hpi : 0 < 4 * π / 3 := by positivity
  have heq : unitCone Set.univ = Metric.ball (0 : E) 1 \ {(0 : E)} := by
    ext y; simp [unitCone, Metric.mem_ball, dist_zero_right, norm_pos_iff, and_comm]
  rw [heq, measure_sdiff_null (measure_singleton (0 : E)), volume_unit_ball_E,
    ENNReal.toReal_ofReal hpi.le, div_self hpi.ne']

lemma sigma_mono {A B : Set E} (hAB : A ⊆ B) : sigma A ≤ sigma B := by
  unfold sigma
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine ENNReal.toReal_mono (volume_unitCone_ne_top B) (measure_mono ?_)
  intro y hy; exact ⟨hy.1, hy.2.1, hAB hy.2.2⟩

lemma sigma_mono_on_sphere {A B : Set E}
    (hAB : ∀ u : E, ‖u‖ = 1 → u ∈ A → u ∈ B) : sigma A ≤ sigma B := by
  unfold sigma
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine ENNReal.toReal_mono (volume_unitCone_ne_top B) (measure_mono ?_)
  intro y hy
  refine ⟨hy.1, hy.2.1, hAB (‖y‖⁻¹ • y) ?_ hy.2.2⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy.1), inv_mul_cancel₀ (ne_of_gt hy.1)]

lemma sigma_preimage_isometry (R : E ≃ₗᵢ[ℝ] E) (A : Set E) :
    sigma (R ⁻¹' A) = sigma A := by
  unfold sigma; congr 2
  have hpre : R ⁻¹' unitCone A = unitCone (R ⁻¹' A) := by
    ext y; simp only [Set.mem_preimage, unitCone, Set.mem_ofPred_eq, R.norm_map, map_smul]
  rw [← hpre]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding (unitCone A)

lemma sigma_union_le (A B : Set E) : sigma (A ∪ B) ≤ sigma A + sigma B := by
  unfold sigma; rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hu : unitCone (A ∪ B) = unitCone A ∪ unitCone B := by
    ext y; simp only [unitCone, Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [hu]
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨volume_unitCone_ne_top A, volume_unitCone_ne_top B⟩)
    (measure_union_le (unitCone A) (unitCone B))
  rwa [ENNReal.toReal_add (volume_unitCone_ne_top A) (volume_unitCone_ne_top B)] at hle

lemma sigma_union_add_inter {A B : Set E} (hB : MeasurableSet B) :
    sigma (A ∪ B) + sigma (A ∩ B) = sigma A + sigma B := by
  unfold sigma; rw [← add_div, ← add_div]
  congr 1
  have hu : unitCone (A ∪ B) = unitCone A ∪ unitCone B := by
    ext y; simp only [unitCone, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hi : unitCone (A ∩ B) = unitCone A ∩ unitCone B := by
    ext y; simp only [unitCone, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hu, hi, ← ENNReal.toReal_add (volume_unitCone_ne_top (A ∪ B) |> fun h => hu ▸ h)
    (volume_unitCone_ne_top (A ∩ B) |> fun h => hi ▸ h),
    ← ENNReal.toReal_add (volume_unitCone_ne_top A) (volume_unitCone_ne_top B),
    measure_union_add_inter (unitCone A) (measurableSet_unitCone hB)]

lemma sigma_compl {A : Set E} (hA : MeasurableSet A) : sigma Aᶜ = 1 - sigma A := by
  have hu := sigma_union_add_inter (A := Aᶜ) hA
  have h1 : Aᶜ ∪ A = Set.univ := Set.compl_union_self A
  have h2 : Aᶜ ∩ A = ∅ := Set.compl_inter_self A
  have h0 : sigma ∅ = 0 := by
    unfold sigma
    have : unitCone ∅ = ∅ := by ext y; simp [unitCone]
    simp [this]
  rw [h1, h2, sigma_univ, h0] at hu
  linarith

theorem sigma_sum_le_one {ι : Type*} (F : Finset ι) (A : ι → Set E)
    (hm : ∀ i ∈ F, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (F : Set ι) (fun i => A i ∩ Metric.sphere (0 : E) 1)) :
    ∑ i ∈ F, sigma (A i) ≤ 1 := by
  have hdisjC : Set.PairwiseDisjoint (F : Set ι) (fun i => unitCone (A i)) := by
    intro i hi j hj hij
    change Disjoint (unitCone (A i)) (unitCone (A j))
    rw [Set.disjoint_left]; intro y hyi hyj
    have hnorm : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyi.1), inv_mul_cancel₀ (ne_of_gt hyi.1)]
    exact Set.disjoint_left.mp (hdisj hi hj hij)
      ⟨hyi.2.2, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩
      ⟨hyj.2.2, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  have hvol_sum : ∑ i ∈ F, volume (unitCone (A i)) ≤ volume (Metric.ball (0 : E) 1) := by
    rw [← measure_biUnion_finset hdisjC (fun i hi => measurableSet_unitCone (hm i hi))]
    refine measure_mono fun y hy => ?_
    rcases Set.mem_iUnion₂.mp hy with ⟨i, _, hyi⟩
    exact unitCone_subset_ball (A i) hyi
  have hpi : 0 < 4 * π / 3 := by positivity
  have hto : ∑ i ∈ F, (volume (unitCone (A i))).toReal ≤ 4 * π / 3 := by
    rw [← ENNReal.toReal_sum (fun i _ => volume_unitCone_ne_top (A i))]
    have hle := ENNReal.toReal_mono (by rw [volume_unit_ball_E]; exact ENNReal.ofReal_ne_top) hvol_sum
    rwa [volume_unit_ball_E, ENNReal.toReal_ofReal hpi.le] at hle
  unfold sigma; rw [← Finset.sum_div, div_le_one hpi]; exact hto


noncomputable def spherePt (z φ : ℝ) : E :=
  !₂[Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z]

lemma norm_spherePt {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    ‖spherePt z φ‖ = 1 := by
  have hsq : ‖spherePt z φ‖ ^ 2 = 1 := by
    rw [norm_sq_E_eq]
    simp only [spherePt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    calc (Real.sqrt (1 - z ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - z ^ 2) * Real.sin φ) ^ 2 + z ^ 2
        = Real.sqrt (1 - z ^ 2) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + z ^ 2 := by ring
      _ = (1 - z ^ 2) * 1 + z ^ 2 := by rw [Real.sq_sqrt h1, Real.sin_sq_add_cos_sq]
      _ = 1 := by ring
  nlinarith [norm_nonneg (spherePt z φ)]

lemma measurable_spherePt : Measurable (fun p : ℝ × ℝ => spherePt p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).comp continuous_fst |>.mul
      (Real.continuous_cos.comp continuous_snd)).measurable
  · exact ((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).comp continuous_fst |>.mul
      (Real.continuous_sin.comp continuous_snd)).measurable
  · exact continuous_fst.measurable

private lemma lintegral_Ioo_zero_one_sq :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ 2) = ENNReal.ofReal (1 / 3) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun t : ℝ => t ^ 2) (Set.Ioc 0 1) volume :=
    (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun t : ℝ => t ^ 2) :=
    Filter.Eventually.of_forall fun t => sq_nonneg t
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  norm_num

theorem lintegral_E_spherical {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f x =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π, f (t • spherePt z φ) := by
  rw [lintegral_E_eq_prod]
  have hmProd : Measurable (fun p : (ℝ × ℝ) × ℝ => f !₂[p.1.1, p.1.2, p.2]) :=
    hf.comp equivEProd.symm.measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmProd.aemeasurable]
  have hstep1 : ∀ z : ℝ,
      ∫⁻ q : ℝ × ℝ, f !₂[q.1, q.2, z] =
      ∫⁻ φ in Set.Ioo (-π) π, ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal w * f !₂[w * Real.cos φ, w * Real.sin φ, z] := by
    intro z
    rw [← lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ => f !₂[q.1, q.2, z])]
    have htar : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
    rw [htar]
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z]) := by
      refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
      exact hf.comp (measurable_vec3
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).measurable
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).measurable
        measurable_const)
    have hswap := MeasureTheory.setLIntegral_prod_symm
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-π) π)
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z])
      hm1.aemeasurable.restrict
    rw [Measure.volume_eq_prod]
    simpa [smul_eq_mul, polarCoord] using hswap
  simp_rw [hstep1]
  have hm_zφ : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal w * f !₂[w * Real.cos p.2, w * Real.sin p.2, p.1]) := by
    have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal p.2 * f !₂[p.2 * Real.cos p.1.2, p.2 * Real.sin p.1.2, p.1.1]) := by
      refine (ENNReal.measurable_ofReal.comp measurable_snd).mul ?_
      exact hf.comp (measurable_vec3
        (continuous_snd.mul (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))).measurable
        (continuous_snd.mul (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).measurable
        (continuous_fst.comp continuous_fst).measurable)
    exact hm3.lintegral_prod_right'
  rw [MeasureTheory.lintegral_lintegral_swap hm_zφ.aemeasurable]
  have hstep3 : ∀ φ : ℝ,
      (∫⁻ z : ℝ, ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal w * f !₂[w * Real.cos φ, w * Real.sin φ, z]) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, f (t • spherePt z φ) := by
    intro φ
    let G : ℝ × ℝ → ℝ≥0∞ := fun zw =>
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun w => ENNReal.ofReal w * f !₂[w * Real.cos φ, w * Real.sin φ, zw.1]) zw.2
    have hmG : Measurable G := by
      have hsub : MeasurableSet { zw : ℝ × ℝ | (0 : ℝ) < zw.2 } :=
        measurableSet_lt measurable_const measurable_snd
      have hinner : Measurable (fun zw : ℝ × ℝ =>
          ENNReal.ofReal zw.2 * f !₂[zw.2 * Real.cos φ, zw.2 * Real.sin φ, zw.1]) := by
        refine (ENNReal.measurable_ofReal.comp measurable_snd).mul ?_
        exact hf.comp (measurable_vec3
          (continuous_snd.mul continuous_const).measurable
          (continuous_snd.mul continuous_const).measurable
          measurable_fst)
      have heqG : G = Set.indicator { zw : ℝ × ℝ | (0 : ℝ) < zw.2 }
          (fun zw : ℝ × ℝ => ENNReal.ofReal zw.2 * f !₂[zw.2 * Real.cos φ, zw.2 * Real.sin φ, zw.1]) := by
        ext zw; by_cases h : (0 : ℝ) < zw.2 <;> simp [G, Set.indicator, h]
      rw [heqG]; exact hinner.indicator hsub
    have hzw_eq : (∫⁻ z : ℝ, ∫⁻ w in Set.Ioi (0 : ℝ),
        ENNReal.ofReal w * f !₂[w * Real.cos φ, w * Real.sin φ, z]) = ∫⁻ zw : ℝ × ℝ, G zw := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hmG.aemeasurable]
      refine lintegral_congr fun z => ?_
      exact (lintegral_indicator measurableSet_Ioi
        (fun w => ENNReal.ofReal w * f !₂[w * Real.cos φ, w * Real.sin φ, z])).symm
    rw [hzw_eq, ← lintegral_comp_polarCoord_symm G]
    have htar : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
    rw [htar]
    let H : ℝ × ℝ → ℝ≥0∞ := fun p =>
      Set.indicator (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) π)
        (fun q => ENNReal.ofReal (q.1 ^ 2) *
          (ENNReal.ofReal (Real.sin q.2) *
            f (q.1 • !₂[Real.sin q.2 * Real.cos φ, Real.sin q.2 * Real.sin φ, Real.cos q.2]))) p
    have hcongr : Set.EqOn
        (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • G (polarCoord.symm p)) H
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) := by
      rintro ⟨t, ϑ⟩ ⟨ht, hϑ⟩
      simp only [Set.mem_Ioi, Set.mem_Ioo] at ht hϑ
      simp only [smul_eq_mul, polarCoord]
      change ENNReal.ofReal t * G (t * Real.cos ϑ, t * Real.sin ϑ) = H (t, ϑ)
      by_cases hϑpos : 0 < ϑ
      · have hsin_pos : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑpos hϑ.2
        have htsin_mem : t * Real.sin ϑ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (mul_pos ht hsin_pos)
        have hmem : (t, ϑ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) π := ⟨ht, ⟨hϑpos, hϑ.2⟩⟩
        have hvec : (!₂[t * Real.sin ϑ * Real.cos φ, t * Real.sin ϑ * Real.sin φ, t * Real.cos ϑ] : E) =
            t • !₂[Real.sin ϑ * Real.cos φ, Real.sin ϑ * Real.sin φ, Real.cos ϑ] := by
          ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
        simp only [G, H, Set.indicator_of_mem htsin_mem, Set.indicator_of_mem hmem, hvec]
        rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, ← mul_assoc (ENNReal.ofReal (t ^ 2)),
          ← ENNReal.ofReal_mul (sq_nonneg t)]
        congr 2; ring
      · push Not at hϑpos
        have hsin_le : Real.sin ϑ ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -ϑ) (by linarith [hϑ.1])
          rw [Real.sin_neg] at this; linarith
        have htsin_not : t * Real.sin ϑ ∉ Set.Ioi (0 : ℝ) :=
          Set.mem_Ioi.not.mpr (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hsin_le))
        have hnot : (t, ϑ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) π := fun h => not_lt.mpr hϑpos h.2.1
        simp [G, H, Set.indicator_of_notMem htsin_not, Set.indicator_of_notMem hnot]
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
    have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) π ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π :=
      Set.prod_mono subset_rfl (fun ϑ hϑ => ⟨by linarith [Real.pi_pos, hϑ.1], hϑ.2⟩)
    dsimp only [H]
    rw [setLIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      Set.inter_eq_self_of_subset_left hsub]
    have hm12 : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (q.1 ^ 2) *
          (ENNReal.ofReal (Real.sin q.2) *
            f (q.1 • !₂[Real.sin q.2 * Real.cos φ, Real.sin q.2 * Real.sin φ, Real.cos q.2]))) := by
      refine (ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_fst).measurable).mul ?_
      refine (ENNReal.measurable_ofReal.comp (Real.continuous_sin.comp continuous_snd).measurable).mul ?_
      exact hf.comp (measurable_fst.smul (measurable_vec3
        ((Real.continuous_sin.comp continuous_snd).mul continuous_const).measurable
        ((Real.continuous_sin.comp continuous_snd).mul continuous_const).measurable
        (Real.continuous_cos.comp continuous_snd).measurable))
    rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hm12.aemeasurable.restrict]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hmϑ : Measurable (fun ϑ : ℝ =>
        ENNReal.ofReal (Real.sin ϑ) *
          f (t • !₂[Real.sin ϑ * Real.cos φ, Real.sin ϑ * Real.sin φ, Real.cos ϑ])) := by
      refine (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).mul ?_
      exact hf.comp ((continuous_const_smul t).measurable.comp (measurable_vec3
        (Real.continuous_sin.mul continuous_const).measurable
        (Real.continuous_sin.mul continuous_const).measurable
        Real.continuous_cos.measurable))
    dsimp only
    rw [lintegral_const_mul _ hmϑ]
    congr 1
    have himg : Real.cos '' Set.Ioo (0 : ℝ) π = Set.Ioo (-1 : ℝ) 1 := by
      ext z; constructor
      · rintro ⟨ϑ, ⟨h0, hpi⟩, rfl⟩
        exact ⟨by have := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self ⟨h0, hpi⟩)
                    (Set.right_mem_Icc.mpr Real.pi_pos.le) hpi; simpa using this,
               by have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
                    (Set.Ioo_subset_Icc_self ⟨h0, hpi⟩) h0; simpa using this⟩
      · intro ⟨hlo, hhi⟩
        refine ⟨Real.arccos z, ⟨?_, ?_⟩, Real.cos_arccos hlo.le hhi.le⟩
        · have h := Real.arccos_lt_arccos hlo.le hhi le_rfl; simpa [Real.arccos_one] using h
        · have h := Real.arccos_lt_arccos le_rfl hlo hhi.le; simpa [Real.arccos_neg_one] using h
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun ϑ _ => (Real.hasDerivAt_cos ϑ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ hϑ => ?_
    have hsin_pos : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2
    rw [abs_neg, abs_of_pos hsin_pos]
    have hsq : Real.sqrt (1 - Real.cos ϑ ^ 2) = Real.sin ϑ := by
      have : 1 - Real.cos ϑ ^ 2 = Real.sin ϑ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ϑ]
      rw [this, Real.sqrt_sq hsin_pos.le]
    simp only [spherePt, hsq]
  simp_rw [hstep3]
  have hm_φt : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 ^ 2) * ∫⁻ z in Set.Ioo (-1 : ℝ) 1, f (p.2 • spherePt z p.1)) := by
    refine (ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_snd).measurable).mul ?_
    have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ => f (q.1.2 • spherePt q.2 q.1.1)) :=
      hf.comp ((measurable_snd.comp measurable_fst).smul
        (measurable_spherePt.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
    exact hm3.lintegral_prod_right'
  rw [MeasureTheory.lintegral_lintegral_swap hm_φt.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hm_φz : Measurable (fun p : ℝ × ℝ => f (t • spherePt p.2 p.1)) :=
    hf.comp ((continuous_const_smul t).measurable.comp (measurable_spherePt.comp measurable_swap))
  rw [lintegral_const_mul _ hm_φz.lintegral_prod_right']
  congr 1
  exact MeasureTheory.lintegral_lintegral_swap hm_φz.aemeasurable

theorem volume_unitCone_eq_archimedes {A : Set E} (hA : MeasurableSet A) :
    volume (unitCone A) =
      ENNReal.ofReal (1 / 3) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
          Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) := by
  let indC : E → ℝ≥0∞ := Set.indicator (unitCone A) (fun _ => (1 : ℝ≥0∞))
  have hmC : Measurable indC := measurable_const.indicator (measurableSet_unitCone hA)
  have h0 : volume (unitCone A) = ∫⁻ x : E, indC x := by
    rw [lintegral_indicator (measurableSet_unitCone hA)]; simp
  rw [h0, lintegral_E_spherical hmC]
  have ht_congr : Set.EqOn
      (fun t : ℝ => ENNReal.ofReal (t ^ 2) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π, indC (t • spherePt z φ))
      (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun t => ENNReal.ofReal (t ^ 2) *
        ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
          Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    by_cases ht1 : t < 1
    · have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
      rw [Set.indicator_of_mem hmem]
      apply congrArg (ENNReal.ofReal (t ^ 2) * ·)
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      have hn : ‖t • spherePt z φ‖ = t := by
        rw [norm_smul, norm_spherePt hz φ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
      have hsc : t⁻¹ • (t • spherePt z φ) = spherePt z φ := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      have hiff : t • spherePt z φ ∈ unitCone A ↔ spherePt z φ ∈ A := by
        simp only [unitCone, Set.mem_ofPred_eq, hn, hsc, ht, ht1, true_and]
      by_cases hm : spherePt z φ ∈ A
      · simp [indC, Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
      · simp [indC, Set.indicator_of_notMem (hiff.not.mpr hm), Set.indicator_of_notMem hm]
    · have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht1 h.2
      rw [Set.indicator_of_notMem hnot]
      have hzero : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Ioo (-π) π, indC (t • spherePt z φ) = 0 := by
        intro z hz φ _
        have hn : ‖t • spherePt z φ‖ = t := by
          rw [norm_smul, norm_spherePt hz φ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
        have hnotC : t • spherePt z φ ∉ unitCone A := fun hc => ht1 (hn ▸ hc.2.1)
        simp [indC, Set.indicator_of_notMem hnotC]
      have h0' : (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π, indC (t • spherePt z φ)) = 0 := by
        calc (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π, indC (t • spherePt z φ))
            = ∫⁻ z in Set.Ioo (-1 : ℝ) 1, (0 : ℝ≥0∞) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
              rw [setLIntegral_congr_fun measurableSet_Ioo (hzero z hz), lintegral_zero]
          _ = 0 := lintegral_zero
      change ENNReal.ofReal (t ^ 2) * (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π, indC (t • spherePt z φ)) = 0
      rw [h0', mul_zero]
  have hsubI : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
  have hm_t2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ 2)) :=
    ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable
  rw [setLIntegral_congr_fun measurableSet_Ioi ht_congr, setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hsubI, lintegral_mul_const _ hm_t2,
    lintegral_Ioo_zero_one_sq]

theorem sigma_eq_archimedes {A : Set E} (hA : MeasurableSet A) :
    sigma A =
      (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
        Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)).toReal / (4 * π) := by
  unfold sigma
  rw [volume_unitCone_eq_archimedes hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma lintegral_spherePt_eq_sigma {A : Set E} (hA : MeasurableSet A) :
    (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
      Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
    ENNReal.ofReal (4 * π * sigma A) := by
  have hfin : (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
      Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≠ ⊤ := by
    have hbound : ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
        Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) ≤
        ∫⁻ _z in Set.Ioo (-1 : ℝ) 1, ∫⁻ _φ in Set.Ioo (-π) π, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Ioo fun z _ =>
        setLIntegral_mono' measurableSet_Ioo fun φ _ => ?_
      by_cases h : spherePt z φ ∈ A <;> simp [Set.indicator, h]
    refine ne_top_of_le_ne_top ?_ hbound
    simp only [setLIntegral_const, one_mul, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [sigma_eq_archimedes hA, mul_div_cancel₀ _ (by positivity : (4 * π : ℝ) ≠ 0),
    ENNReal.ofReal_toReal hfin]

theorem sigma_ge_of_inner_lb {A : Set E} (hA : MeasurableSet A) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g z)
    (hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (g z) ≤ ∫⁻ φ in Set.Ioo (-π) π,
        Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) :
    (∫ z in Set.Ioo (-1 : ℝ) 1, g z) / (4 * π) ≤ sigma A := by
  have h4pi : 0 < 4 * π := by positivity
  have hle : ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (4 * π * sigma A) := by
    rw [← lintegral_spherePt_eq_sigma hA]
    exact setLIntegral_mono' measurableSet_Ioo hslice
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nn)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hnn_ae] at hle
  have hleR := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h4pi.le (sigma_nonneg A))).mp hle
  exact (div_le_iff₀' h4pi).mpr hleR

theorem sigma_le_of_inner_ub {A : Set E} (hA : MeasurableSet A) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume)
    (hg_nn : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g z)
    (hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) ≤
        ENNReal.ofReal (g z)) :
    sigma A ≤ (∫ z in Set.Ioo (-1 : ℝ) 1, g z) / (4 * π) := by
  have h4pi : 0 < 4 * π := by positivity
  have hle : ENNReal.ofReal (4 * π * sigma A) ≤ ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (g z) := by
    rw [← lintegral_spherePt_eq_sigma hA]
    exact setLIntegral_mono' measurableSet_Ioo hslice
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nn)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hnn_ae] at hle
  have hleR := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo hg_nn)).mp hle
  exact (le_div_iff₀' h4pi).mpr hleR


theorem sigma_cap_z_gt {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    sigma { u : E | c < u 2 } = (1 - c) / 2 := by
  have hm : MeasurableSet { u : E | c < u 2 } :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ 2).measurable
  rw [sigma_eq_archimedes hm]
  have hinner : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π,
        Set.indicator { u : E | c < u 2 } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
      Set.indicator (Set.Ioo c 1) (fun _ => ENNReal.ofReal (2 * π)) z := by
    intro z hz
    by_cases hzc : c < z
    · have hmem : z ∈ Set.Ioo c 1 := ⟨hzc, hz.2⟩
      rw [Set.indicator_of_mem hmem]
      have hconst : Set.EqOn
          (fun φ => Set.indicator { u : E | c < u 2 } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ))
          (fun _ => (1 : ℝ≥0∞)) (Set.Ioo (-π) π) := fun φ _ => by simp [spherePt, Set.indicator, hzc]
      rw [setLIntegral_congr_fun measurableSet_Ioo hconst, setLIntegral_const, one_mul,
        Real.volume_Ioo]
      congr 1; ring
    · have hnot : z ∉ Set.Ioo c 1 := fun h => hzc h.1
      rw [Set.indicator_of_notMem hnot]
      have hzero : Set.EqOn
          (fun φ => Set.indicator { u : E | c < u 2 } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ))
          (fun _ => (0 : ℝ≥0∞)) (Set.Ioo (-π) π) := fun φ _ => by simp [spherePt, Set.indicator, hzc]
      rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo hc1 le_rfl),
    setLIntegral_const, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - c)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

theorem sigma_cap_inner_gt {n : E} (hn : ‖n‖ = 1) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    sigma { u : E | c < inner ℝ u n } = (1 - c) / 2 := by
  rcases exists_isometry_map_unit_to_e2 n hn with ⟨R, hRn⟩
  have hpre : { u : E | c < inner ℝ u n } = R ⁻¹' { v : E | c < v 2 } := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hi : inner ℝ (R u) (R n) = inner ℝ u n := R.inner_map_map u n
    rw [hRn, inner_E_eq] at hi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, zero_add] at hi
    rw [← hi]
  rw [hpre, sigma_preimage_isometry, sigma_cap_z_gt hc1 hc2]

theorem sigma_cap_inner_le {n : E} (hn : ‖n‖ = 1) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    sigma { u : E | inner ℝ u n ≤ -c } = (1 - c) / 2 := by
  have hneg : ‖-n‖ = 1 := by simpa using hn
  have hle : sigma { u : E | c < inner ℝ u (-n) } ≤ sigma { u : E | inner ℝ u n ≤ -c } :=
    sigma_mono fun u hu => by simp only [Set.mem_ofPred_eq, inner_neg_right] at hu ⊢; linarith
  have hge : sigma { u : E | inner ℝ u n ≤ -c } ≤ 1 - sigma { u : E | -c < inner ℝ u n } := by
    have hcomp : { u : E | inner ℝ u n ≤ -c } = ({ u : E | -c < inner ℝ u n })ᶜ := by
      ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hm_gt : MeasurableSet { u : E | -c < inner ℝ u n } :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    rw [hcomp, sigma_compl hm_gt]
  have hgt1 := sigma_cap_inner_gt hneg hc1 hc2
  have hgt2 := sigma_cap_inner_gt hn (by linarith : -1 ≤ -c) (by linarith : -c ≤ 1)
  linarith

noncomputable def psiCap (d z : ℝ) : ℝ :=
  if |z| < Real.sqrt (1 - d ^ 2) then Real.arcsin (d / Real.sqrt (1 - z ^ 2))
  else if 0 < d then π / 2 else if d < 0 then -(π / 2) else 0

lemma psiCap_neg (d z : ℝ) : psiCap (-d) z = -psiCap d z := by
  unfold psiCap; simp only [neg_sq]
  by_cases h : |z| < Real.sqrt (1 - d ^ 2)
  · simp only [h, ↓reduceIte, neg_div, Real.arcsin_neg]
  · simp only [h, ↓reduceIte]
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · simp [show 0 < -d by linarith, show ¬ (0 < d) by linarith, hd]
    · simp
    · simp [show ¬ (0 < -d) by linarith, show -d < 0 by linarith, hd]

lemma psiCap_mem_Icc (d z : ℝ) : psiCap d z ∈ Set.Icc (-(π / 2)) (π / 2) := by
  unfold psiCap
  split_ifs
  · exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma psiCap_nonneg {d : ℝ} (hd : 0 ≤ d) {z : ℝ} (_hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ psiCap d z := by
  unfold psiCap
  split_ifs with h1 h2 h3
  · exact Real.arcsin_nonneg.mpr (div_nonneg hd (Real.sqrt_nonneg _))
  · linarith [Real.pi_pos]
  · linarith
  · rfl

lemma psiCap_mono {d1 d2 : ℝ} (h12 : d1 ≤ d2) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    psiCap d1 z ≤ psiCap d2 z := by
  set r : ℝ := Real.sqrt (1 - z ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
  have hiff : ∀ d : ℝ, |z| < Real.sqrt (1 - d ^ 2) ↔ |d| < r := by
    intro d; constructor
    · intro h
      have hnn : 0 ≤ 1 - d ^ 2 := by
        by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at h; linarith [abs_nonneg z]
      have hsq : z ^ 2 < 1 - d ^ 2 := by
        have hlt := sq_lt_sq' (by linarith [abs_nonneg z, Real.sqrt_nonneg (1 - d ^ 2)]) h
        rwa [sq_abs, Real.sq_sqrt hnn] at hlt
      have : |d| ^ 2 < r ^ 2 := by
        rw [sq_abs]; dsimp only [r]; rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; linarith
      nlinarith [abs_nonneg d, hr_pos]
    · intro h
      have hsq : d ^ 2 < 1 - z ^ 2 := by
        have hlt := sq_lt_sq' (by linarith [abs_nonneg d, hr_pos]) h
        rw [sq_abs] at hlt; dsimp only [r] at hlt
        rwa [Real.sq_sqrt (by nlinarith [hz.1, hz.2])] at hlt
      have : |z| ^ 2 < Real.sqrt (1 - d ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg z])]; linarith
      nlinarith [abs_nonneg z, Real.sqrt_nonneg (1 - d ^ 2)]
  unfold psiCap; simp_rw [hiff]
  by_cases h1 : |d1| < r <;> by_cases h2 : |d2| < r
  · simp only [h1, h2, ↓reduceIte]
    exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_right h12 hr_pos.le)
  · simp only [h1, h2, ↓reduceIte]
    have hd2_ge : r ≤ |d2| := not_lt.mp h2
    have hd2_pos : 0 < d2 := by
      have hlt1 := abs_lt.mp h1; by_contra hle; push Not at hle
      rw [abs_of_nonpos hle] at hd2_ge; linarith
    simp only [hd2_pos, ↓reduceIte]; exact Real.arcsin_le_pi_div_two _
  · simp only [h1, h2, ↓reduceIte]
    have hd1_ge : r ≤ |d1| := not_lt.mp h1
    have hd1_neg : d1 < 0 := by
      have hlt2 := abs_lt.mp h2; by_contra hge; push Not at hge
      rw [abs_of_nonneg hge] at hd1_ge; linarith
    simp only [show ¬ (0 < d1) by linarith, hd1_neg, ↓reduceIte]
    exact Real.neg_pi_div_two_le_arcsin _
  · simp only [h1, h2, ↓reduceIte]
    have hd1_ge : r ≤ |d1| := not_lt.mp h1
    have hd2_ge : r ≤ |d2| := not_lt.mp h2
    have hd1_ne : d1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hd1_ge; linarith
    have hd2_ne : d2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hd2_ge; linarith
    rcases lt_or_gt_of_ne hd1_ne with h1n | h1p <;> rcases lt_or_gt_of_ne hd2_ne with h2n | h2p
    · simp [not_lt.mpr h1n.le, h1n, not_lt.mpr h2n.le, h2n]
    · simp [not_lt.mpr h1n.le, h1n, h2p]; linarith [Real.pi_pos]
    · linarith
    · simp [h1p, h2p]

lemma measurable_psiCap (d : ℝ) : Measurable (psiCap d) := by
  unfold psiCap
  refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
  exact Real.continuous_arcsin.measurable.comp
    (measurable_const.div (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable)

lemma integrableOn_psiCap (d : ℝ) : IntegrableOn (psiCap d) (Set.Ioo (-1 : ℝ) 1) volume := by
  refine Integrable.mono' (g := fun _ => π / 2) (integrableOn_const (by simp [Real.volume_Ioo]))
    (measurable_psiCap d).aestronglyMeasurable ?_
  filter_upwards with z; rw [Real.norm_eq_abs, abs_le]; exact psiCap_mem_Icc d z

lemma measure_cos_le_slice {d z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    volume ({ φ ∈ Set.Ioo (-π) π | Real.sqrt (1 - z ^ 2) * Real.cos φ ≤ -d }) =
      ENNReal.ofReal (π - 2 * psiCap d z) := by
  set r : ℝ := Real.sqrt (1 - z ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
  have hiff : |z| < Real.sqrt (1 - d ^ 2) ↔ |d| < r := by
    constructor
    · intro h
      have hnn : 0 ≤ 1 - d ^ 2 := by
        by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at h; linarith [abs_nonneg z]
      have hsq : z ^ 2 < 1 - d ^ 2 := by
        have hlt := sq_lt_sq' (by linarith [abs_nonneg z, Real.sqrt_nonneg (1 - d ^ 2)]) h
        rwa [sq_abs, Real.sq_sqrt hnn] at hlt
      have : |d| ^ 2 < r ^ 2 := by
        rw [sq_abs]; dsimp only [r]; rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; linarith
      nlinarith [abs_nonneg d, hr_pos]
    · intro h
      have hsq : d ^ 2 < 1 - z ^ 2 := by
        have hlt := sq_lt_sq' (by linarith [abs_nonneg d, hr_pos]) h
        rw [sq_abs] at hlt; dsimp only [r] at hlt
        rwa [Real.sq_sqrt (by nlinarith [hz.1, hz.2])] at hlt
      have : |z| ^ 2 < Real.sqrt (1 - d ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by nlinarith [sq_nonneg z])]; linarith
      nlinarith [abs_nonneg z, Real.sqrt_nonneg (1 - d ^ 2)]
  unfold psiCap; simp_rw [hiff]
  split_ifs with hlt hpos hneg
  · set α : ℝ := π / 2 + Real.arcsin (d / r)
    have hdr_Ioo : -(1 : ℝ) < d / r ∧ d / r < 1 :=
      abs_lt.mp (by rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hlt)
    have hα_pos : 0 < α := by
      have := Real.arcsin_lt_arcsin (by norm_num : (-1 : ℝ) ≤ -1) hdr_Ioo.1 hdr_Ioo.2.le
      rw [Real.arcsin_neg_one] at this; dsimp only [α]; linarith
    have hα_lt_pi : α < π := by
      have := Real.arcsin_lt_arcsin hdr_Ioo.1.le hdr_Ioo.2 (by norm_num : (1 : ℝ) ≤ 1)
      rw [Real.arcsin_one] at this; dsimp only [α]; linarith
    have hcos_α : Real.cos α = -(d / r) := by
      have h1 : α = Real.arccos (-(d / r)) := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]; dsimp only [α]; ring
      rw [h1, Real.cos_arccos (by linarith) (by linarith)]
    have hset : { φ ∈ Set.Ioo (-π) π | r * Real.cos φ ≤ -d } =
        Set.Ioc (-π) (-α) ∪ Set.Ico α π := by
      ext φ; constructor
      · rintro ⟨⟨h1, h2⟩, hcos⟩
        have hc : Real.cos |φ| ≤ Real.cos α := by
          rw [Real.cos_abs, hcos_α, ← neg_div]; exact (le_div_iff₀ hr_pos).mpr (by linarith)
        have habs_le : α ≤ |φ| := by
          by_contra hlt_abs; push Not at hlt_abs
          have hst := Real.strictAntiOn_cos ⟨abs_nonneg φ, (abs_lt.mpr ⟨h1, h2⟩).le⟩
            ⟨hα_pos.le, hα_lt_pi.le⟩ hlt_abs
          linarith
        rcases le_or_gt 0 φ with hφ | hφ
        · rw [abs_of_nonneg hφ] at habs_le; exact Or.inr ⟨habs_le, h2⟩
        · rw [abs_of_neg hφ] at habs_le; exact Or.inl ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨h1, by linarith⟩, ?_⟩
          have hc := Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, hα_lt_pi.le⟩
            ⟨by linarith, by linarith⟩ (by linarith : α ≤ -φ)
          rw [Real.cos_neg, hcos_α, ← neg_div] at hc
          linarith [(le_div_iff₀ hr_pos).mp hc]
        · refine ⟨⟨by linarith, h2⟩, ?_⟩
          have hc := Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, hα_lt_pi.le⟩
            ⟨by linarith, h2.le⟩ h1
          rw [hcos_α, ← neg_div] at hc
          linarith [(le_div_iff₀ hr_pos).mp hc]
    rw [hset, measure_union (Set.disjoint_left.mpr fun φ h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ico,
      Real.volume_Ioc, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; dsimp only [α]; ring
  · have hdr : r ≤ d := by have := not_lt.mp hlt; rwa [abs_of_pos hpos] at this
    have hempty : { φ ∈ Set.Ioo (-π) π | r * Real.cos φ ≤ -d } = ∅ := by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      rintro ⟨h1, h2⟩
      have hne : |φ| < π := abs_lt.mpr ⟨h1, h2⟩
      have hst := Real.strictAntiOn_cos ⟨abs_nonneg φ, hne.le⟩
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hne
      rw [Real.cos_abs, Real.cos_pi] at hst; nlinarith
    rw [hempty, measure_empty, show π - 2 * (π / 2) = 0 by ring, ENNReal.ofReal_zero]
  · have hdr : d ≤ -r := by have := not_lt.mp hlt; rw [abs_of_neg hneg] at this; linarith
    have hfull : { φ ∈ Set.Ioo (-π) π | r * Real.cos φ ≤ -d } = Set.Ioo (-π) π := by
      ext φ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _; nlinarith [Real.cos_le_one φ]
    rw [hfull, Real.volume_Ioo]; congr 1; ring
  · exfalso; have hd0 : d = 0 := by linarith
    rw [hd0, abs_zero] at hlt; exact hlt hr_pos

theorem integral_psiCap_eq {d : ℝ} (hd1 : -1 ≤ d) (hd2 : d ≤ 1) :
    ∫ z in Set.Ioo (-1 : ℝ) 1, psiCap d z = π * d := by
  let e0 : E := !₂[1, 0, 0]
  have he0 : ‖e0‖ = 1 := by
    have h : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_E_eq]; simp [e0]
    nlinarith [norm_nonneg e0]
  have hcap := sigma_cap_inner_le he0 hd1 hd2
  have hmA : MeasurableSet { u : E | inner ℝ u e0 ≤ -d } :=
    measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const
  rw [sigma_eq_archimedes hmA] at hcap
  have hslice : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ φ in Set.Ioo (-π) π,
        Set.indicator { u : E | inner ℝ u e0 ≤ -d } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
      ENNReal.ofReal (π - 2 * psiCap d z) := by
    intro z hz
    have hset : { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ { u : E | inner ℝ u e0 ≤ -d } } =
        { φ ∈ Set.Ioo (-π) π | Real.sqrt (1 - z ^ 2) * Real.cos φ ≤ -d } := by
      ext φ; simp [spherePt, e0, inner_E_eq]
    have hmS : MeasurableSet { φ : ℝ | spherePt z φ ∈ { u : E | inner ℝ u e0 ≤ -d } } :=
      hmA.preimage (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
    have heq : (fun φ => Set.indicator { u : E | inner ℝ u e0 ≤ -d } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) =
        Set.indicator { φ : ℝ | spherePt z φ ∈ { u : E | inner ℝ u e0 ≤ -d } } (fun _ => (1 : ℝ≥0∞)) := by
      ext φ; simp [Set.indicator]
    rw [heq, setLIntegral_indicator hmS, setLIntegral_const, one_mul, Set.inter_comm,
      show Set.Ioo (-π) π ∩ { φ : ℝ | spherePt z φ ∈ { u : E | inner ℝ u e0 ≤ -d } } =
        { φ ∈ Set.Ioo (-π) π | spherePt z φ ∈ { u : E | inner ℝ u e0 ≤ -d } } by ext φ; simp,
      hset, measure_cos_le_slice hz]
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice] at hcap
  have hint : IntegrableOn (fun z => π - 2 * psiCap d z) (Set.Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_const (by simp [Real.volume_Ioo])).sub ((integrableOn_psiCap d).const_mul 2)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (fun z => π - 2 * psiCap d z) :=
    Filter.Eventually.of_forall fun z => by change 0 ≤ π - 2 * psiCap d z; linarith [(psiCap_mem_Icc d z).2]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z _ => by linarith [(psiCap_mem_Icc d z).2])] at hcap
  rw [integral_sub (integrableOn_const (by simp [Real.volume_Ioo])) ((integrableOn_psiCap d).const_mul 2),
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), integral_const_mul] at hcap
  rw [div_eq_iff (by positivity : (4 * π : ℝ) ≠ 0)] at hcap
  linarith


noncomputable def dccWeight (c : E) (ρ : ℝ) (x : E) : ℝ≥0∞ :=
  Set.indicator (Metric.ball c ρ)
    (fun x => ENNReal.ofReal ((Real.sqrt (ρ ^ 2 - ‖x - c‖ ^ 2))⁻¹)) x

lemma measurable_dccWeight (c : E) (ρ : ℝ) : Measurable (dccWeight c ρ) := by
  unfold dccWeight
  refine Measurable.indicator ?_ Metric.isOpen_ball.measurableSet
  exact ENNReal.measurable_ofReal.comp
    ((continuous_sqrt.comp (continuous_const.sub
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))).measurable.inv)

lemma dccWeight_add (c : E) (ρ : ℝ) (y : E) :
    dccWeight c ρ (c + y) = dccWeight 0 ρ y := by
  unfold dccWeight
  have hmem : c + y ∈ Metric.ball c ρ ↔ y ∈ Metric.ball (0 : E) ρ := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hy : y ∈ Metric.ball (0 : E) ρ
  · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    simp only [add_sub_cancel_left, sub_zero]
  · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]

lemma dccWeight_isometry (R : E ≃ₗᵢ[ℝ] E) (ρ : ℝ) (y : E) :
    dccWeight 0 ρ (R y) = dccWeight 0 ρ y := by
  unfold dccWeight
  have hmem : R y ∈ Metric.ball (0 : E) ρ ↔ y ∈ Metric.ball (0 : E) ρ := by
    simp [Metric.mem_ball, dist_zero_right, R.norm_map]
  by_cases hy : y ∈ Metric.ball (0 : E) ρ
  · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    simp [R.norm_map]
  · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]

theorem dcc_eq_radial {c : E} {ρ : ℝ} (hρ : 0 < ρ) {S : Set E} (hS : MeasurableSet S) :
    ∫⁻ x in S, dccWeight c ρ x =
      ENNReal.ofReal (4 * π * ρ ^ 2) *
        ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ S }) := by
  have hmS0 : MeasurableSet ((fun y : E => c + y) ⁻¹' S) :=
    hS.preimage (continuous_const.add continuous_id).measurable
  have htr : ∫⁻ x in S, dccWeight c ρ x =
      ∫⁻ y : E, Set.indicator ((fun y : E => c + y) ⁻¹' S) (dccWeight 0 ρ) y := by
    have hmp : MeasurePreserving (fun y : E => c + y) volume volume := measurePreserving_add_left volume c
    have hemb : MeasurableEmbedding (fun y : E => c + y) := (Homeomorph.addLeft c).measurableEmbedding
    rw [← lintegral_indicator hS, ← hmp.lintegral_comp_emb hemb]
    refine lintegral_congr fun y => ?_
    by_cases hy : c + y ∈ S
    · have hy' : y ∈ (fun y : E => c + y) ⁻¹' S := hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy', dccWeight_add]
    · have hy' : y ∉ (fun y : E => c + y) ⁻¹' S := hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [htr]
  set S0 : Set E := (fun y : E => c + y) ⁻¹' S
  have hmF : Measurable (Set.indicator S0 (dccWeight 0 ρ)) := (measurable_dccWeight 0 ρ).indicator hmS0
  rw [lintegral_E_spherical hmF]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ 2) *
        (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
          Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ)) =
      Set.indicator (Set.Ioo (0 : ℝ) ρ) (fun t =>
        ENNReal.ofReal (4 * π) *
          ENNReal.ofReal (t ^ 2 / Real.sqrt (ρ ^ 2 - t ^ 2) * sigma { v : E | c + t • v ∈ S })) t := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    by_cases htρ : t < ρ
    · have hmem : t ∈ Set.Ioo (0 : ℝ) ρ := ⟨ht, htρ⟩
      rw [Set.indicator_of_mem hmem]
      have hsq_pos : 0 < ρ ^ 2 - t ^ 2 := by nlinarith
      have hA_meas : MeasurableSet { v : E | c + t • v ∈ S } :=
        hS.preimage (continuous_const.add (continuous_const_smul t)).measurable
      have hpt : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Ioo (-π) π,
          Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ) =
          ENNReal.ofReal ((Real.sqrt (ρ ^ 2 - t ^ 2))⁻¹) *
            Set.indicator { v : E | c + t • v ∈ S } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) := by
        intro z hz φ _
        have hn : ‖t • spherePt z φ‖ = t := by
          rw [norm_smul, norm_spherePt hz φ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
        have hB : t • spherePt z φ ∈ Metric.ball (0 : E) ρ := by
          rw [Metric.mem_ball, dist_zero_right, hn]; exact htρ
        by_cases hmem : c + t • spherePt z φ ∈ S
        · have hmem0 : t • spherePt z φ ∈ S0 := hmem
          have hmemA : spherePt z φ ∈ { v : E | c + t • v ∈ S } := hmem
          simp [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmemA, dccWeight,
            Set.indicator_of_mem hB, hn]
        · have hmem0 : t • spherePt z φ ∉ S0 := hmem
          have hmemA : spherePt z φ ∉ { v : E | c + t • v ∈ S } := hmem
          simp [Set.indicator_of_notMem hmem0, Set.indicator_of_notMem hmemA]
      have hint_eq : (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
            Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ)) =
          ENNReal.ofReal ((Real.sqrt (ρ ^ 2 - t ^ 2))⁻¹) *
            ENNReal.ofReal (4 * π * sigma { v : E | c + t • v ∈ S }) := by
        rw [← lintegral_spherePt_eq_sigma hA_meas]
        have h1 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
            (∫⁻ φ in Set.Ioo (-π) π, Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ)) =
            ENNReal.ofReal ((Real.sqrt (ρ ^ 2 - t ^ 2))⁻¹) *
              ∫⁻ φ in Set.Ioo (-π) π, Set.indicator { v : E | c + t • v ∈ S } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ) := by
          intro z hz
          have hm1 : Measurable (fun φ : ℝ =>
              Set.indicator { v : E | c + t • v ∈ S } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) :=
            (measurable_const.indicator hA_meas).comp
              (measurable_spherePt.comp (measurable_const.prodMk measurable_id))
          rw [setLIntegral_congr_fun measurableSet_Ioo (hpt z hz), lintegral_const_mul _ hm1]
        have hm2 : Measurable (fun z : ℝ =>
            ∫⁻ φ in Set.Ioo (-π) π, Set.indicator { v : E | c + t • v ∈ S } (fun _ => (1 : ℝ≥0∞)) (spherePt z φ)) :=
          ((measurable_const.indicator hA_meas).comp measurable_spherePt).lintegral_prod_right'
        rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_const_mul _ hm2]
      rw [hint_eq, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg t),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hnot : t ∉ Set.Ioo (0 : ℝ) ρ := fun h => htρ h.2
      rw [Set.indicator_of_notMem hnot]
      have h0 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ ∈ Set.Ioo (-π) π,
          Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ) = 0 := by
        intro z hz φ _
        have hn : ‖t • spherePt z φ‖ = t := by
          rw [norm_smul, norm_spherePt hz φ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
        have hnotB : t • spherePt z φ ∉ Metric.ball (0 : E) ρ := by
          rw [Metric.mem_ball, dist_zero_right, hn]; exact htρ
        by_cases hmem : t • spherePt z φ ∈ S0 <;> simp [Set.indicator, hmem, dccWeight, hnotB]
      have h0' : (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
          Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ)) = 0 := by
        calc _ = ∫⁻ z in Set.Ioo (-1 : ℝ) 1, (0 : ℝ≥0∞) :=
              setLIntegral_congr_fun measurableSet_Ioo fun z hz => by
                rw [setLIntegral_congr_fun measurableSet_Ioo (h0 z hz), lintegral_zero]
          _ = 0 := lintegral_zero
      change ENNReal.ofReal (t ^ 2) * (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo (-π) π,
          Set.indicator S0 (dccWeight 0 ρ) (t • spherePt z φ)) = 0
      rw [h0', mul_zero]
  have hsubI : Set.Ioo (0 : ℝ) ρ ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hsubI]
  have himg : (fun u : ℝ => u * ρ) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) ρ := by
    ext t; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨mul_pos hu0 hρ, by nlinarith⟩
    · intro ⟨ht0, htρ⟩
      exact ⟨t / ρ, ⟨div_pos ht0 hρ, (div_lt_one hρ).mpr htρ⟩, div_mul_cancel₀ t hρ.ne'⟩
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u _ => ((hasDerivAt_id' u).mul_const ρ).hasDerivWithinAt)
    (fun u1 _ u2 _ h => mul_right_cancel₀ hρ.ne' h)]
  have hcongr2 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal |1 * ρ| *
        (ENNReal.ofReal (4 * π) *
          ENNReal.ofReal ((u * ρ) ^ 2 / Real.sqrt (ρ ^ 2 - (u * ρ) ^ 2) *
            sigma { v : E | c + (u * ρ) • v ∈ S })) =
      ENNReal.ofReal (4 * π * ρ ^ 2) *
        ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ S }) := by
    intro u hu
    rw [one_mul, abs_of_pos hρ, ← mul_assoc, ← ENNReal.ofReal_mul hρ.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : Real.sqrt (ρ ^ 2 - (u * ρ) ^ 2) = ρ * Real.sqrt (1 - u ^ 2) := by
      have : ρ ^ 2 - (u * ρ) ^ 2 = ρ ^ 2 * (1 - u ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    rw [hsq]
    have hne : ρ ≠ 0 := hρ.ne'
    field_simp [hne]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr2, lintegral_const_mul']
  exact ENNReal.ofReal_ne_top

private lemma lintegral_u_sq_div_sqrt :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2)) =
      ENNReal.ofReal (π / 4) := by
  let f : ℝ → ℝ := fun u => u ^ 2 / Real.sqrt (1 - u ^ 2)
  let F : ℝ → ℝ := fun u => (1 / 2) * (Real.arcsin u - u * Real.sqrt (1 - u ^ 2))
  have hF_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (f u) u := by
    intro u hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
      Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
    have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-2 * u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1; ring
      exact h1.sqrt h1u.ne'
    have hd := (hd_asin.sub ((hasDerivAt_id' u).mul hd_sq)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    dsimp only [f]
    have hspos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
    have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    field_simp [hspos.ne']
    nlinarith [hsq]
  let b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hb_mono : Monotone b := fun m n hmn => by
    dsimp only [b]
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) h1 h2
    linarith
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n => by
    dsimp only [b]
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hb_lt1 : ∀ n : ℕ, b n < 1 := fun n => by
    dsimp only [b]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hunion : Set.Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (b n) := by
    ext u; simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨hu0, hu1⟩
      rcases exists_nat_gt (1 / (1 - u)) with ⟨n, hn⟩
      refine ⟨n, hu0, ?_⟩
      dsimp only [b]
      have h1 : 1 / ((n : ℝ) + 2) < 1 - u := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (by linarith : 0 < 1 - u)).mp hn
        nlinarith
      linarith
    · rintro ⟨n, hu0, hub⟩; exact ⟨hu0, lt_of_le_of_lt hub (hb_lt1 n)⟩
  have hseg : ∀ n : ℕ,
      ∫⁻ u in Set.Ioc (0 : ℝ) (b n), ENNReal.ofReal (f u) = ENNReal.ofReal (F (b n)) := by
    intro n
    have hcont : ContinuousOn f (Set.Icc 0 (b n)) := by
      refine (continuous_pow 2).continuousOn.div ?_ (fun u hu => ?_)
      · exact (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
      · exact (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2, hb_lt1 n])).ne'
    have hint : IntegrableOn f (Set.Ioc 0 (b n)) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (b n))] f :=
      Filter.Eventually.of_forall fun u => div_nonneg (sq_nonneg u) (Real.sqrt_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (hb_pos n).le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hF_deriv u ⟨by rw [Set.uIcc_of_le (hb_pos n).le] at hu; linarith [hu.1],
        by rw [Set.uIcc_of_le (hb_pos n).le] at hu; linarith [hu.2, hb_lt1 n]⟩)
      (hcont.intervalIntegrable_of_Icc (hb_pos n).le)
    have hF0 : F 0 = 0 := by dsimp only [F]; rw [Real.arcsin_zero]; ring
    rw [hftc, hF0, sub_zero]
  change ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u) = ENNReal.ofReal (π / 4)
  rw [hunion, setLIntegral_iUnion_of_directed _
    (fun m n => ⟨max m n, Set.Ioc_subset_Ioc_right (hb_mono (le_max_left m n)),
      Set.Ioc_subset_Ioc_right (hb_mono (le_max_right m n))⟩)]
  simp_rw [hseg]
  have hF_tendsto : Tendsto (fun n : ℕ => F (b n)) atTop (nhds (π / 4)) := by
    have hb_lim : Tendsto b atTop (nhds (1 : ℝ)) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_; push_cast; ring
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at h1
      exact h1
    have hF_cont : Continuous F :=
      continuous_const.mul (Real.continuous_arcsin.sub
        (continuous_id.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))
    have h1 : F 1 = π / 4 := by simp [F, Real.arcsin_one]; ring
    rw [← h1]
    exact hF_cont.continuousAt.tendsto.comp hb_lim
  have hF_mono : Monotone (fun n : ℕ => ENNReal.ofReal (F (b n))) := fun m n hmn => by
    dsimp only
    rw [← hseg m, ← hseg n]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (hb_mono hmn))
  exact tendsto_nhds_unique (tendsto_atTop_iSup hF_mono) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF_tendsto)

theorem dcc_cone_eq {c : E} {ρ : ℝ} (hρ : 0 < ρ) {C : Set E} (hC : MeasurableSet C)
    (hC_cone : ∀ t : ℝ, 0 < t → ∀ x, t • x ∈ C ↔ x ∈ C) :
    ∫⁻ x in { x : E | x - c ∈ C }, dccWeight c ρ x =
      ENNReal.ofReal (sigma C * (π ^ 2 * ρ ^ 2)) := by
  have hmS : MeasurableSet { x : E | x - c ∈ C } :=
    hC.preimage (continuous_id.sub continuous_const).measurable
  rw [dcc_eq_radial hρ hmS]
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ { x : E | x - c ∈ C } }) =
      ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2)) * ENNReal.ofReal (sigma C) := by
    intro u hu
    have hset : { v : E | c + (u * ρ) • v ∈ { x : E | x - c ∈ C } } = C := by
      ext v; simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
      exact hC_cone (u * ρ) (mul_pos hu.1 hρ) v
    rw [hset, ENNReal.ofReal_mul (div_nonneg (sq_nonneg u) (Real.sqrt_nonneg _))]
  have hm_u : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_pow 2).measurable.div (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable)
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_mul_const _ hm_u,
    lintegral_u_sq_div_sqrt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem dcc_univ_eq (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x : E, dccWeight c ρ x = ENNReal.ofReal (π ^ 2 * ρ ^ 2) := by
  have h := dcc_cone_eq (c := c) hρ MeasurableSet.univ (fun _ _ _ => Iff.rfl)
  have hu : { x : E | x - c ∈ (Set.univ : Set E) } = Set.univ := by ext x; simp
  rw [hu, Measure.restrict_univ, sigma_univ, one_mul] at h
  exact h

theorem dcc_ge_of_shell_lb {c : E} {ρ r0 c0 : ℝ} (hρ : 0 < ρ)
    (hr0_nn : 0 ≤ r0) (hr0_lt1 : r0 < 1) (hc0 : 0 ≤ c0)
    {S : Set E} (hS : MeasurableSet S)
    (hsh : ∀ u ∈ Set.Ioo r0 1, c0 * (1 - r0 / u) ≤ sigma { v : E | c + (u * ρ) • v ∈ S }) :
    ENNReal.ofReal (c0 * (2 * fCC r0) * (π ^ 2 * ρ ^ 2)) ≤ ∫⁻ x in S, dccWeight c ρ x := by
  rw [dcc_eq_radial hρ hS]
  let g : ℝ → ℝ := fun u => (u ^ 2 - r0 * u) / Real.sqrt (1 - u ^ 2)
  let G : ℝ → ℝ := fun u => (1 / 2) * (-Real.arccos u + (2 * r0 - u) * Real.sqrt (1 - u ^ 2))
  have hG_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd_acos : HasDerivAt (fun t => -Real.arccos t) (1 / Real.sqrt (1 - u ^ 2)) u := by
      convert (Real.hasDerivAt_arccos (by linarith [hu.1]) (by linarith [hu.2])).neg using 1; ring
    have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (-2 * u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1; ring
      exact h1.sqrt h1u.ne'
    have hd_lin : HasDerivAt (fun t : ℝ => 2 * r0 - t) (-1) u := by
      convert (hasDerivAt_const u (2 * r0)).sub (hasDerivAt_id' u) using 1; ring
    have hd := (hd_acos.add (hd_lin.mul hd_sq)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    dsimp only [g]
    have hspos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
    have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    field_simp [hspos.ne']
    nlinarith [hsq]
  have hint_lb : ENNReal.ofReal (c0 * (π / 2 * fCC r0)) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ S }) := by
    have hfor_b : ∀ b : ℝ, r0 < b → b < 1 →
        ENNReal.ofReal (c0 * (G b - G r0)) ≤
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ S }) := by
      intro b hrb hb1
      have hsub : Set.Ioc r0 b ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1, hr0_nn], by linarith [hu.2, hb1]⟩
      have hcont_g : ContinuousOn g (Set.Icc r0 b) := by
        refine ((continuous_pow 2).sub (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn fun u hu => ?_
        exact (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2, hr0_nn, hb1])).ne'
      have hcont : ContinuousOn (fun u => c0 * g u) (Set.Icc r0 b) := continuousOn_const.mul hcont_g
      have hint : IntegrableOn (fun u => c0 * g u) (Set.Ioc r0 b) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc r0 b)] (fun u => c0 * g u) :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => by
          change 0 ≤ c0 * ((u ^ 2 - r0 * u) / Real.sqrt (1 - u ^ 2))
          have : 0 ≤ u ^ 2 - r0 * u := by nlinarith [hu.1, hr0_nn]
          exact mul_nonneg hc0 (div_nonneg this (Real.sqrt_nonneg _)))
      have hftc : ∫ u in Set.Ioc r0 b, c0 * g u = c0 * (G b - G r0) := by
        rw [← intervalIntegral.integral_of_le hrb.le, intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => by
            rw [Set.uIcc_of_le hrb.le] at hu
            exact hG_deriv u ⟨by linarith [hu.1, hr0_nn], by linarith [hu.2, hb1]⟩)
          (hcont_g.intervalIntegrable_of_Icc hrb.le)
      rw [← hftc, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
      refine le_trans ?_ (lintegral_mono_set hsub)
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      apply ENNReal.ofReal_le_ofReal
      have hu_pos : 0 < u := by linarith [hu.1, hr0_nn]
      have hu_Ioo : u ∈ Set.Ioo r0 1 := ⟨hu.1, lt_of_le_of_lt hu.2 hb1⟩
      have h1 := hsh u hu_Ioo
      have hrew : c0 * g u = u ^ 2 / Real.sqrt (1 - u ^ 2) * (c0 * (1 - r0 / u)) := by
        dsimp only [g]; field_simp [hu_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg u) (Real.sqrt_nonneg _))
    let bn : ℕ → ℝ := fun n => 1 - (1 - r0) / ((n : ℝ) + 2)
    have hbn_gt : ∀ n : ℕ, r0 < bn n := fun n => by
      dsimp only [bn]
      have : (1 - r0) / ((n : ℝ) + 2) < 1 - r0 :=
        div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hbn_lt1 : ∀ n : ℕ, bn n < 1 := fun n => by
      dsimp only [bn]; have : 0 < (1 - r0) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity); linarith
    have hbn_lim : Tendsto bn atTop (nhds (1 : ℝ)) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_; push_cast; ring
      have hmul : Tendsto (fun n : ℕ => (1 - r0) * (1 / ((n : ℝ) + 2))) atTop (nhds ((1 - r0) * 0)) :=
        tendsto_const_nhds.mul hinv
      simpa [bn, div_eq_mul_inv] using tendsto_const_nhds.sub hmul
    have hG_cont : Continuous G :=
      continuous_const.mul (Real.continuous_arccos.neg.add
        ((continuous_const.sub continuous_id).mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))
    have hG1 : G 1 - G r0 = π / 2 * fCC r0 := by
      unfold fCC; simp only [G, Real.arccos_one, one_pow, sub_self, Real.sqrt_zero, mul_zero,
        neg_zero, add_zero]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]; ring
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c0 * (G (bn n) - G r0))) atTop
        (nhds (ENNReal.ofReal (c0 * (π / 2 * fCC r0)))) := by
      rw [← hG1]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((hG_cont.continuousAt.tendsto.comp hbn_lim).sub tendsto_const_nhds))
    exact le_of_tendsto' hlim fun n => hfor_b (bn n) (hbn_gt n) (hbn_lt1 n)
  calc ENNReal.ofReal (c0 * (2 * fCC r0) * (π ^ 2 * ρ ^ 2))
      = ENNReal.ofReal (4 * π * ρ ^ 2) * ENNReal.ofReal (c0 * (π / 2 * fCC r0)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (4 * π * ρ ^ 2) *
          ∫⁻ u in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (u ^ 2 / Real.sqrt (1 - u ^ 2) * sigma { v : E | c + (u * ρ) • v ∈ S }) :=
        mul_le_mul_of_nonneg_left hint_lb bot_le

private lemma lintegral_disk_inv_sqrt {a : ℝ} (ha : 0 < a) :
    ∫⁻ q in { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 },
      ENNReal.ofReal ((Real.sqrt (a ^ 2 - (q.1 ^ 2 + q.2 ^ 2)))⁻¹) =
    ENNReal.ofReal (2 * π * a) := by
  have hmD : MeasurableSet { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } :=
    measurableSet_lt (((continuous_pow 2).comp continuous_fst).add
      ((continuous_pow 2).comp continuous_snd)).measurable measurable_const
  rw [← lintegral_indicator hmD, ← lintegral_comp_polarCoord_symm]
  have htar : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [htar]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        Set.indicator { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 }
          (fun q => ENNReal.ofReal ((Real.sqrt (a ^ 2 - (q.1 ^ 2 + q.2 ^ 2)))⁻¹))
          (polarCoord.symm p))
      (Set.indicator (Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-π) π)
        (fun q => ENNReal.ofReal (q.1 / Real.sqrt (a ^ 2 - q.1 ^ 2))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    simp only [Set.mem_Ioi, Set.mem_Ioo] at hr hφ
    simp only [smul_eq_mul, polarCoord]
    change ENNReal.ofReal r * Set.indicator { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 }
        (fun q => ENNReal.ofReal ((Real.sqrt (a ^ 2 - (q.1 ^ 2 + q.2 ^ 2)))⁻¹))
        (r * Real.cos φ, r * Real.sin φ) =
      Set.indicator (Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-π) π)
        (fun q => ENNReal.ofReal (q.1 / Real.sqrt (a ^ 2 - q.1 ^ 2))) (r, φ)
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    by_cases hra : r < a
    · have h1 : (r * Real.cos φ, r * Real.sin φ) ∈ { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } := by
        change (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < a ^ 2; rw [hsq]; nlinarith
      have h2 : (r, φ) ∈ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-π) π := ⟨⟨hr, hra⟩, hφ⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hsq, ← ENNReal.ofReal_mul hr.le, div_eq_mul_inv]
    · have h1 : (r * Real.cos φ, r * Real.sin φ) ∉ { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } := by
        change ¬ ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < a ^ 2); rw [hsq]; nlinarith
      have h2 : (r, φ) ∉ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-π) π := fun h => hra h.1.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  have hsubA : Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo (-π) π ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π :=
    Set.prod_mono (fun r hr => hr.1) subset_rfl
  have hmR : Measurable (fun r : ℝ => ENNReal.ofReal (r / Real.sqrt (a ^ 2 - r ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_id.div (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable)
  have hmP : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 / Real.sqrt (a ^ 2 - q.1 ^ 2))) :=
    hmR.comp measurable_fst
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_self_of_subset_left hsubA, Measure.volume_eq_prod,
    MeasureTheory.setLIntegral_prod _ hmP.aemeasurable.restrict]
  simp_rw [setLIntegral_const, Real.volume_Ioo]
  rw [lintegral_mul_const _ hmR]
  have hrad : ∫⁻ r in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (r / Real.sqrt (a ^ 2 - r ^ 2)) =
      ENNReal.ofReal a := by
    let bn : ℕ → ℝ := fun n => a * (1 - 1 / ((n : ℝ) + 2))
    have hbn_mono : Monotone bn := fun m n hmn => by
      dsimp only [bn]
      have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) h1 h2
      nlinarith
    have hbn_pos : ∀ n : ℕ, 0 < bn n := fun n => by
      dsimp only [bn]
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith
    have hbn_lta : ∀ n : ℕ, bn n < a := fun n => by
      dsimp only [bn]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith [ha, hpos]
    have hunion : Set.Ioo (0 : ℝ) a = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (bn n) := by
      ext r; simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · rintro ⟨hr0, hra⟩
        rcases exists_nat_gt (a / (a - r)) with ⟨n, hn⟩
        refine ⟨n, hr0, ?_⟩
        dsimp only [bn]
        have h1 : a / ((n : ℝ) + 2) < a - r := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ (by linarith : 0 < a - r)).mp hn
          nlinarith
        have h2 : a * (1 - 1 / ((n : ℝ) + 2)) = a - a / ((n : ℝ) + 2) := by ring
        linarith
      · rintro ⟨n, hr0, hrb⟩; exact ⟨hr0, lt_of_le_of_lt hrb (hbn_lta n)⟩
    have hseg : ∀ n : ℕ,
        ∫⁻ r in Set.Ioc (0 : ℝ) (bn n), ENNReal.ofReal (r / Real.sqrt (a ^ 2 - r ^ 2)) =
        ENNReal.ofReal (a - Real.sqrt (a ^ 2 - (bn n) ^ 2)) := by
      intro n
      have hcont : ContinuousOn (fun r => r / Real.sqrt (a ^ 2 - r ^ 2)) (Set.Icc 0 (bn n)) := by
        refine continuous_id.continuousOn.div
          (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn fun r hr => ?_
        exact (Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2, hbn_lta n])).ne'
      have hint : IntegrableOn (fun r => r / Real.sqrt (a ^ 2 - r ^ 2)) (Set.Ioc 0 (bn n)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (bn n))] (fun r => r / Real.sqrt (a ^ 2 - r ^ 2)) :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr =>
          div_nonneg hr.1.le (Real.sqrt_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le (hbn_pos n).le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => -Real.sqrt (a ^ 2 - r ^ 2))
        (fun r hr => by
          rw [Set.uIcc_of_le (hbn_pos n).le] at hr
          have ha2 : 0 < a ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2, hbn_lta n]
          have h1 : HasDerivAt (fun s : ℝ => a ^ 2 - s ^ 2) (-2 * r) r := by
            convert (hasDerivAt_const r (a ^ 2)).sub (hasDerivAt_pow 2 r) using 1; ring
          convert (h1.sqrt ha2.ne').neg using 1
          have hspos : 0 < Real.sqrt (a ^ 2 - r ^ 2) := Real.sqrt_pos.mpr ha2
          field_simp [hspos.ne'])
        (hcont.intervalIntegrable_of_Icc (hbn_pos n).le)
      rw [hftc]; congr 1
      rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq ha.le]; ring
    rw [hunion, setLIntegral_iUnion_of_directed _
      (fun m n => ⟨max m n, Set.Ioc_subset_Ioc_right (hbn_mono (le_max_left m n)),
        Set.Ioc_subset_Ioc_right (hbn_mono (le_max_right m n))⟩)]
    simp_rw [hseg]
    have hbn_lim : Tendsto bn atTop (nhds a) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_; push_cast; ring
      have h1 : Tendsto (fun n : ℕ => a * (1 - 1 / ((n : ℝ) + 2))) atTop (nhds (a * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      simpa [bn] using h1
    have hF_lim : Tendsto (fun n : ℕ => a - Real.sqrt (a ^ 2 - (bn n) ^ 2)) atTop (nhds a) := by
      have hc : Continuous (fun r : ℝ => a - Real.sqrt (a ^ 2 - r ^ 2)) :=
        continuous_const.sub (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      have h0 : a - Real.sqrt (a ^ 2 - a ^ 2) = a := by simp
      have hcomp : Tendsto (fun n : ℕ => a - Real.sqrt (a ^ 2 - bn n ^ 2)) atTop (nhds (a - Real.sqrt (a ^ 2 - a ^ 2))) :=
        hc.continuousAt.tendsto.comp hbn_lim
      rwa [h0] at hcomp
    have hF_mono : Monotone (fun n : ℕ => ENNReal.ofReal (a - Real.sqrt (a ^ 2 - (bn n) ^ 2))) := by
      intro m n hmn
      change ENNReal.ofReal (a - Real.sqrt (a ^ 2 - bn m ^ 2)) ≤
        ENNReal.ofReal (a - Real.sqrt (a ^ 2 - bn n ^ 2))
      rw [← hseg m, ← hseg n]
      exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (hbn_mono hmn))
    exact tendsto_nhds_unique (tendsto_atTop_iSup hF_mono) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF_lim)
  rw [hrad, ← ENNReal.ofReal_mul ha.le]
  congr 1; ring

theorem dcc_halfspace_eq {c n : E} (hn : ‖n‖ = 1) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ x in { x : E | t * ρ ≤ inner ℝ (x - c) n }, dccWeight c ρ x =
      ENNReal.ofReal (fCC t * (π ^ 2 * ρ ^ 2)) := by
  have hmH : MeasurableSet { x : E | t * ρ ≤ inner ℝ (x - c) n } :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have htr : ∫⁻ x in { x : E | t * ρ ≤ inner ℝ (x - c) n }, dccWeight c ρ x =
      ∫⁻ y in { y : E | t * ρ ≤ inner ℝ y n }, dccWeight 0 ρ y := by
    have hmp : MeasurePreserving (fun y : E => c + y) volume volume := measurePreserving_add_left volume c
    have hemb : MeasurableEmbedding (fun y : E => c + y) := (Homeomorph.addLeft c).measurableEmbedding
    have hmH0 : MeasurableSet { y : E | t * ρ ≤ inner ℝ y n } :=
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
    rw [← lintegral_indicator hmH, ← lintegral_indicator hmH0, ← hmp.lintegral_comp_emb hemb]
    refine lintegral_congr fun y => ?_
    by_cases hy : t * ρ ≤ inner ℝ y n
    · have hy1 : c + y ∈ { x : E | t * ρ ≤ inner ℝ (x - c) n } := by simpa [add_sub_cancel_left] using hy
      have hy2 : y ∈ { y : E | t * ρ ≤ inner ℝ y n } := hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2, dccWeight_add]
    · have hy1 : c + y ∉ { x : E | t * ρ ≤ inner ℝ (x - c) n } := by simpa [add_sub_cancel_left] using hy
      have hy2 : y ∉ { y : E | t * ρ ≤ inner ℝ y n } := hy
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  rw [htr]
  rcases exists_isometry_map_unit_to_e2 n hn with ⟨R, hRn⟩
  have hrot : ∫⁻ y in { y : E | t * ρ ≤ inner ℝ y n }, dccWeight 0 ρ y =
      ∫⁻ y in { y : E | t * ρ ≤ y 2 }, dccWeight 0 ρ y := by
    have hmH0 : MeasurableSet { y : E | t * ρ ≤ inner ℝ y n } :=
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hmZ : MeasurableSet { y : E | t * ρ ≤ y 2 } :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).measurableSet
    rw [← lintegral_indicator hmH0, ← lintegral_indicator hmZ]
    conv_rhs => rw [← R.measurePreserving.lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun y => ?_
    have hi : inner ℝ (R y) (R n) = inner ℝ y n := R.inner_map_map y n
    rw [hRn, inner_E_eq] at hi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, zero_add] at hi
    by_cases hy : t * ρ ≤ inner ℝ y n
    · have hy1 : y ∈ { y : E | t * ρ ≤ inner ℝ y n } := hy
      have hy2 : R y ∈ { y : E | t * ρ ≤ y 2 } := by change t * ρ ≤ (R y) 2; linarith
      rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2, dccWeight_isometry]
    · have hy1 : y ∉ { y : E | t * ρ ≤ inner ℝ y n } := hy
      have hy2 : R y ∉ { y : E | t * ρ ≤ y 2 } := by change ¬ (t * ρ ≤ (R y) 2); linarith
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  rw [hrot]
  have hmZ : MeasurableSet { y : E | t * ρ ≤ y 2 } :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).measurableSet
  rw [← lintegral_indicator hmZ, lintegral_E_eq_prod]
  have hmP : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      Set.indicator { y : E | t * ρ ≤ y 2 } (dccWeight 0 ρ) !₂[p.1.1, p.1.2, p.2]) :=
    ((measurable_dccWeight 0 ρ).indicator hmZ).comp equivEProd.symm.measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmP.aemeasurable]
  have hslice : ∀ z : ℝ,
      (∫⁻ q : ℝ × ℝ, Set.indicator { y : E | t * ρ ≤ y 2 } (dccWeight 0 ρ) !₂[q.1, q.2, z]) =
      Set.indicator (Set.Ico (t * ρ) ρ) (fun z => ENNReal.ofReal (2 * π * Real.sqrt (ρ ^ 2 - z ^ 2))) z := by
    intro z
    by_cases hz : z ∈ Set.Ico (t * ρ) ρ
    · rw [Set.indicator_of_mem hz]
      have ha_pos : 0 < Real.sqrt (ρ ^ 2 - z ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2, mul_nonneg ht0 hρ.le])
      set a : ℝ := Real.sqrt (ρ ^ 2 - z ^ 2)
      have ha_sq : a ^ 2 = ρ ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith [hz.1, hz.2, mul_nonneg ht0 hρ.le])
      have hmDisk : MeasurableSet { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } :=
        (isOpen_lt (((continuous_pow 2).comp continuous_fst).add
          ((continuous_pow 2).comp continuous_snd)) continuous_const).measurableSet
      rw [← lintegral_disk_inv_sqrt ha_pos, ← lintegral_indicator hmDisk]
      refine lintegral_congr fun q => ?_
      have hmemZ : (!₂[q.1, q.2, z] : E) ∈ { y : E | t * ρ ≤ y 2 } := hz.1
      rw [Set.indicator_of_mem hmemZ]
      have hnorm : ‖(!₂[q.1, q.2, z] : E)‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 + z ^ 2 := by
        rw [norm_sq_E_eq]; simp
      have hiff : (!₂[q.1, q.2, z] : E) ∈ Metric.ball (0 : E) ρ ↔ q.1 ^ 2 + q.2 ^ 2 < a ^ 2 := by
        rw [Metric.mem_ball, dist_zero_right, ha_sq]; constructor
        · intro hlt
          have : ‖(!₂[q.1, q.2, z] : E)‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (!₂[q.1, q.2, z] : E)]
          linarith
        · intro hlt
          have : ‖(!₂[q.1, q.2, z] : E)‖ ^ 2 < ρ ^ 2 := by linarith
          nlinarith [norm_nonneg (!₂[q.1, q.2, z] : E)]
      by_cases hq : q.1 ^ 2 + q.2 ^ 2 < a ^ 2
      · have hqD : q ∈ { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } := hq
        rw [dccWeight, Set.indicator_of_mem (hiff.mpr hq), Set.indicator_of_mem hqD,
          sub_zero, hnorm, ha_sq]
        congr 3; ring
      · have hqD : q ∉ { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < a ^ 2 } := hq
        rw [dccWeight, Set.indicator_of_notMem (mt hiff.mp hq), Set.indicator_of_notMem hqD]
    · rw [Set.indicator_of_notMem hz]
      have hzero : ∀ q : ℝ × ℝ,
          Set.indicator { y : E | t * ρ ≤ y 2 } (dccWeight 0 ρ) !₂[q.1, q.2, z] = 0 := by
        intro q
        by_cases hz1 : t * ρ ≤ z
        · have hz2 : ρ ≤ z := by
            by_contra hlt; push Not at hlt; exact hz ⟨hz1, hlt⟩
          have hnotB : (!₂[q.1, q.2, z] : E) ∉ Metric.ball (0 : E) ρ := by
            rw [Metric.mem_ball, dist_zero_right, not_lt]
            have hsq : ρ ^ 2 ≤ ‖(!₂[q.1, q.2, z] : E)‖ ^ 2 := by
              rw [norm_sq_E_eq]; simp; nlinarith [sq_nonneg q.1, sq_nonneg q.2]
            nlinarith [norm_nonneg (!₂[q.1, q.2, z] : E)]
          simp [Set.indicator, hz1, dccWeight, hnotB]
        · simp [Set.indicator, hz1]
      rw [lintegral_congr hzero, lintegral_zero]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_congr Ico_ae_eq_Ioc]
  have hint : IntegrableOn (fun z => 2 * π * Real.sqrt (ρ ^ 2 - z ^ 2)) (Set.Ioc (t * ρ) ρ) volume :=
    (continuous_const.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (t * ρ) ρ)] (fun z => 2 * π * Real.sqrt (ρ ^ 2 - z ^ 2)) :=
    Filter.Eventually.of_forall fun z => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by nlinarith : t * ρ ≤ ρ)]
  congr 1
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
  · simp [fCC, Real.arccos_one]
  · let H : ℝ → ℝ := fun z => π * (z * Real.sqrt (ρ ^ 2 - z ^ 2) - ρ ^ 2 * Real.arccos (z / ρ))
    have hH_cont : ContinuousOn H (Set.Icc (t * ρ) ρ) := by
      refine (continuous_const.mul ((continuous_id.mul
        (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).sub
        (continuous_const.mul (Real.continuous_arccos.comp (continuous_id.div_const ρ))))).continuousOn
    have hH_deriv : ∀ z ∈ Set.Ioo (t * ρ) ρ, HasDerivAt H (2 * π * Real.sqrt (ρ ^ 2 - z ^ 2)) z := by
      intro z hz
      have h1z : 0 < ρ ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2, mul_nonneg ht0 hρ.le]
      have hz_lt : z / ρ < 1 := (div_lt_one hρ).mpr hz.2
      have hz_gt : -1 < z / ρ := by
        have : 0 ≤ z / ρ := div_nonneg (by nlinarith [hz.1, ht0, hρ]) hρ.le
        linarith
      have hd_sq : HasDerivAt (fun s : ℝ => Real.sqrt (ρ ^ 2 - s ^ 2))
          ((-2 * z) / (2 * Real.sqrt (ρ ^ 2 - z ^ 2))) z := by
        have h1 : HasDerivAt (fun s : ℝ => ρ ^ 2 - s ^ 2) (-2 * z) z := by
          convert (hasDerivAt_const z (ρ ^ 2)).sub (hasDerivAt_pow 2 z) using 1; ring
        exact h1.sqrt h1z.ne'
      have hd_acos : HasDerivAt (fun s : ℝ => Real.arccos (s / ρ))
          (-(1 / Real.sqrt (1 - (z / ρ) ^ 2)) * (1 / ρ)) z := by
        have h1 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (z / ρ) ^ 2))) (z / ρ) :=
          Real.hasDerivAt_arccos hz_gt.ne' hz_lt.ne
        have h2 : HasDerivAt (fun s : ℝ => s / ρ) (1 / ρ) z := by
          simpa using (hasDerivAt_id' z).div_const ρ
        have hc' : HasDerivAt (Real.arccos ∘ fun s : ℝ => s / ρ)
            (-(1 / Real.sqrt (1 - (z / ρ) ^ 2)) * (1 / ρ)) z := HasDerivAt.comp z h1 h2
        exact hc'
      have hd := (((hasDerivAt_id' z).mul hd_sq).sub (hd_acos.const_mul (ρ ^ 2))).const_mul π
      convert hd using 1
      have hspos : 0 < Real.sqrt (ρ ^ 2 - z ^ 2) := Real.sqrt_pos.mpr h1z
      have hsq : Real.sqrt (ρ ^ 2 - z ^ 2) ^ 2 = ρ ^ 2 - z ^ 2 := Real.sq_sqrt h1z.le
      have hsq2 : Real.sqrt (1 - (z / ρ) ^ 2) = Real.sqrt (ρ ^ 2 - z ^ 2) / ρ := by
        have hrew : 1 - (z / ρ) ^ 2 = (ρ ^ 2 - z ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
        rw [hrew, Real.sqrt_div h1z.le, Real.sqrt_sq hρ.le]
      rw [hsq2]
      field_simp [hspos.ne', hρ.ne']
      nlinarith [hsq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by nlinarith : t * ρ ≤ ρ)
      hH_cont hH_deriv
      ((continuous_const.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).intervalIntegrable _ _)
    rw [hftc]
    dsimp only [H]
    rw [div_self hρ.ne', mul_div_cancel_right₀ t hρ.ne', sub_self, Real.sqrt_zero, Real.arccos_one,
      mul_zero, mul_zero, sub_self, mul_zero, zero_sub]
    have hsq3 : Real.sqrt (ρ ^ 2 - (t * ρ) ^ 2) = ρ * Real.sqrt (1 - t ^ 2) := by
      have : ρ ^ 2 - (t * ρ) ^ 2 = ρ ^ 2 * (1 - t ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    rw [hsq3]
    unfold fCC
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring

theorem lintegral_line_chord_le (a v x : E) (hv : ‖v‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ t : ℝ, dccWeight x ρ (a + t • v) ≤ ENNReal.ofReal π := by
  let t0 : ℝ := inner ℝ (x - a) v
  let w : E := (x - a) - t0 • v
  have hwv : inner ℝ w v = 0 := by
    dsimp only [w, t0]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
    simp
  have hpyth : ∀ t : ℝ, ‖(a + t • v) - x‖ ^ 2 = (t - t0) ^ 2 + ‖w‖ ^ 2 := by
    intro t
    have hdiff : (a + t • v) - x = (t - t0) • v - w := by
      dsimp only [w]; rw [sub_smul]; abel
    have hvw : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hwv
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv,
      inner_smul_left, hvw]
    simp
  by_cases ha : 0 < ρ ^ 2 - ‖w‖ ^ 2
  · set r : ℝ := Real.sqrt (ρ ^ 2 - ‖w‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ha
    have hr_sq : r ^ 2 = ρ ^ 2 - ‖w‖ ^ 2 := Real.sq_sqrt ha.le
    have hmem_iff : ∀ t : ℝ, a + t • v ∈ Metric.ball x ρ ↔ t ∈ Set.Ioo (t0 - r) (t0 + r) := by
      intro t
      rw [Metric.mem_ball, dist_eq_norm, Set.mem_Ioo]
      constructor
      · intro hlt
        have hsq : ‖(a + t • v) - x‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg ((a + t • v) - x)]
        rw [hpyth] at hsq
        have : (t - t0) ^ 2 < r ^ 2 := by linarith
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩
        have hsq : ‖(a + t • v) - x‖ ^ 2 < ρ ^ 2 := by rw [hpyth]; nlinarith
        nlinarith [norm_nonneg ((a + t • v) - x)]
    have hcongr : ∀ t : ℝ, dccWeight x ρ (a + t • v) =
        Set.indicator (Set.Ioo (t0 - r) (t0 + r))
          (fun t => ENNReal.ofReal ((Real.sqrt (r ^ 2 - (t - t0) ^ 2))⁻¹)) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (t0 - r) (t0 + r)
      · simp only [dccWeight, Set.indicator_of_mem (hmem_iff t |>.mpr ht), Set.indicator_of_mem ht,
          hpyth, hr_sq]
        congr 3; ring
      · simp [dccWeight, Set.indicator_of_notMem (mt (hmem_iff t).mp ht), Set.indicator_of_notMem ht]
    simp_rw [hcongr]
    rw [lintegral_indicator measurableSet_Ioo]
    let cn : ℕ → ℝ := fun n => r * (1 - 1 / ((n : ℝ) + 2))
    have hcn_mono : Monotone cn := fun m n hmn => by
      dsimp only [cn]
      have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) h1 h2
      nlinarith
    have hcn_pos : ∀ n : ℕ, 0 < cn n := fun n => by
      dsimp only [cn]
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith
    have hcn_ltr : ∀ n : ℕ, cn n < r := fun n => by
      dsimp only [cn]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith [hr_pos, hpos]
    have hunion : Set.Ioo (t0 - r) (t0 + r) = ⋃ n : ℕ, Set.Ioc (t0 - cn n) (t0 + cn n) := by
      ext t; simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        have habs : |t - t0| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
        rcases exists_nat_gt (r / (r - |t - t0|)) with ⟨n, hn⟩
        refine ⟨n, ?_, ?_⟩
        · have hlt : r / ((n : ℝ) + 2) < r - |t - t0| := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ (by linarith : 0 < r - |t - t0|)).mp hn
            nlinarith
          have hcn_eq : cn n = r - r / ((n : ℝ) + 2) := by dsimp only [cn]; ring
          have hlo := (abs_lt.mp (show |t - t0| < cn n by linarith)).1
          linarith
        · have hlt : r / ((n : ℝ) + 2) < r - |t - t0| := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ (by linarith : 0 < r - |t - t0|)).mp hn
            nlinarith
          have hcn_eq : cn n = r - r / ((n : ℝ) + 2) := by dsimp only [cn]; ring
          have hhi := (abs_lt.mp (show |t - t0| < cn n by linarith)).2
          linarith
      · rintro ⟨n, h1, h2⟩; exact ⟨by linarith [hcn_ltr n], by linarith [hcn_ltr n]⟩
    rw [hunion, setLIntegral_iUnion_of_directed _
      (fun m n => ⟨max m n,
        Set.Ioc_subset_Ioc (by linarith [hcn_mono (le_max_left m n)]) (by linarith [hcn_mono (le_max_left m n)]),
        Set.Ioc_subset_Ioc (by linarith [hcn_mono (le_max_right m n)]) (by linarith [hcn_mono (le_max_right m n)])⟩)]
    refine iSup_le fun n => ?_
    have hcont : ContinuousOn (fun t => (Real.sqrt (r ^ 2 - (t - t0) ^ 2))⁻¹)
        (Set.Icc (t0 - cn n) (t0 + cn n)) := by
      refine (continuous_sqrt.comp (continuous_const.sub
        ((continuous_id.sub continuous_const).pow 2))).continuousOn.inv₀ fun t ht => ?_
      have hsub : |t - t0| ≤ cn n := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsq : (t - t0) ^ 2 < r ^ 2 := by rw [← sq_abs]; nlinarith [hcn_ltr n, abs_nonneg (t - t0)]
      change Real.sqrt (r ^ 2 - (t - t0) ^ 2) ≠ 0
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have hint : IntegrableOn (fun t => (Real.sqrt (r ^ 2 - (t - t0) ^ 2))⁻¹)
        (Set.Ioc (t0 - cn n) (t0 + cn n)) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (t0 - cn n) (t0 + cn n))]
        (fun t => (Real.sqrt (r ^ 2 - (t - t0) ^ 2))⁻¹) :=
      Filter.Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (by linarith [hcn_pos n])]
    apply ENNReal.ofReal_le_ofReal
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.arcsin ((t - t0) / r))
      (fun t ht => by
        rw [Set.uIcc_of_le (by linarith [hcn_pos n])] at ht
        have hsub : |t - t0| ≤ cn n := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hlt_r : |t - t0| < r := lt_of_le_of_lt hsub (hcn_ltr n)
        have hdiv_lt : |(t - t0) / r| < 1 := by
          rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hlt_r
        have hIoo := abs_lt.mp hdiv_lt
        have h1 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - ((t - t0) / r) ^ 2)) ((t - t0) / r) :=
          Real.hasDerivAt_arcsin hIoo.1.ne' hIoo.2.ne
        have h2 : HasDerivAt (fun s : ℝ => (s - t0) / r) (1 / r) t := by
          simpa using ((hasDerivAt_id' t).sub (hasDerivAt_const t t0)).div_const r
        have hcomp : HasDerivAt (Real.arcsin ∘ fun s : ℝ => (s - t0) / r)
            ((1 / Real.sqrt (1 - ((t - t0) / r) ^ 2)) * (1 / r)) t :=
          HasDerivAt.comp t h1 h2
        have hcomp' : HasDerivAt (fun s : ℝ => Real.arcsin ((s - t0) / r))
            ((1 / Real.sqrt (1 - ((t - t0) / r) ^ 2)) * (1 / r)) t := hcomp
        convert hcomp' using 1
        have hr2 : 0 < r ^ 2 - (t - t0) ^ 2 := by
          have : (t - t0) ^ 2 < r ^ 2 := by rw [← sq_abs]; nlinarith [hlt_r, abs_nonneg (t - t0)]
          linarith
        have hsq2 : Real.sqrt (1 - ((t - t0) / r) ^ 2) = Real.sqrt (r ^ 2 - (t - t0) ^ 2) / r := by
          have hrew : 1 - ((t - t0) / r) ^ 2 = (r ^ 2 - (t - t0) ^ 2) / r ^ 2 := by field_simp [hr_pos.ne']
          rw [hrew, Real.sqrt_div hr2.le, Real.sqrt_sq hr_pos.le]
        rw [hsq2]; field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hr2).ne'])
      (hcont.intervalIntegrable_of_Icc (by linarith [hcn_pos n]))
    rw [hftc]
    linarith [Real.arcsin_le_pi_div_two ((t0 + cn n - t0) / r),
      Real.neg_pi_div_two_le_arcsin ((t0 - cn n - t0) / r)]
  ·
    have hzero : ∀ t : ℝ, dccWeight x ρ (a + t • v) = 0 := by
      intro t
      have hnotB : a + t • v ∉ Metric.ball x ρ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt]
        have hsq : ρ ^ 2 ≤ ‖(a + t • v) - x‖ ^ 2 := by
          rw [hpyth]; nlinarith [sq_nonneg (t - t0)]
        nlinarith [norm_nonneg ((a + t • v) - x)]
      simp [dccWeight, hnotB]
    rw [lintegral_congr hzero, lintegral_zero]; exact bot_le

end TetrahedronPacking
