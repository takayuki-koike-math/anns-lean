module

public import ANNS.ChapterI.HermitianMatrices
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact

/-! # ANNS Mini-Exercise I.3.3: stability of strict Hermitian inequalities -/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder

namespace ANNS.ChapterI

variable {ι : Type*} [Fintype ι]

/-- The real value of a Hermitian quadratic form. -/
noncomputable def realQuadratic (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ M *ᵥ v).re

theorem realQuadratic_smul (M : Matrix ι ι ℂ) (r : ℝ) (v : ι → ℂ) :
    realQuadratic M (r • v) = r^2 * realQuadratic M v := by
  simp [realQuadratic, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    pow_two, mul_assoc]

theorem posDef_of_realQuadratic_on_sphere {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hpos : ∀ v : ι → ℂ, ‖v‖ = 1 → 0 < realQuadratic M v) : M.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hM, fun v hv => ?_⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by simp [norm_smul, hvpos.ne']
  have hp := hpos _ hnorm
  rw [realQuadratic_smul] at hp
  have hre : 0 < realQuadratic M v := (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hvpos))).mp hp
  apply Complex.pos_iff.mpr
  refine ⟨hre, ?_⟩
  have hs := congrArg Complex.im (hM.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at hs
  linarith

/-- Positive definiteness persists in a continuous Hermitian family. -/
theorem eventually_posDef {T : Type*} [TopologicalSpace T]
    (M : T → Matrix ι ι ℂ) (hM : Continuous M) (hHerm : ∀ t, (M t).IsHermitian)
    {t₀ : T} (h₀ : (M t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (M t).PosDef := by
  have hc : Continuous (fun p : T × (ι → ℂ) => realQuadratic (M p.1) p.2) := by
    unfold realQuadratic dotProduct Matrix.mulVec
    fun_prop
  have he : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ Metric.sphere (0 : ι → ℂ) 1,
      0 < realQuadratic (M t) v := by
    apply (isCompact_sphere (0 : ι → ℂ) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hvzero : v ≠ 0 := by intro hz; simp [hz] at hvnorm
    have hp := (Complex.pos_iff.mp (h₀.dotProduct_mulVec_pos hvzero)).1
    exact (isOpen_lt continuous_const hc).mem_nhds hp
  filter_upwards [he] with t ht
  apply posDef_of_realQuadratic_on_sphere (hHerm t)
  intro v hv
  exact ht v (by simpa [Metric.mem_sphere, dist_zero_right] using hv)

/-- ANNS Mini-Exercise I.3.3(ii). -/
theorem mini_exercise_3_3_ii {T : Type*} [TopologicalSpace T]
    (A B : T → Matrix ι ι ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAH : ∀ t, (A t).IsHermitian) (hBH : ∀ t, (B t).IsHermitian)
    {t₀ : T} (h₀ : (A t₀ - B t₀).PosDef) :
    ∀ᶠ t in 𝓝 t₀, (A t - B t).PosDef :=
  eventually_posDef (fun t => A t - B t) (hA.sub hB) (fun t => (hAH t).sub (hBH t)) h₀

/-- ANNS Mini-Exercise I.3.3(i), with an arbitrary topological parameter space. -/
theorem mini_exercise_3_3_i {T : Type*} [TopologicalSpace T]
    (A B : T → Matrix ι ι ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAH : ∀ t, (A t).IsHermitian) (hBH : ∀ t, (B t).IsHermitian)
    {t₀ : T} (h₀ : (A t₀).PosDef) :
    ∃ U ∈ 𝓝 t₀, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ U, ∀ c : ℝ, |c| < ε → (A t - c • B t).PosDef := by
  have he : ∀ᶠ p : T × ℝ in 𝓝 (t₀, 0), (A p.1 - p.2 • B p.1).PosDef := by
    apply eventually_posDef (fun p : T × ℝ => A p.1 - p.2 • B p.1)
    · exact (hA.comp continuous_fst).sub (continuous_snd.smul (hB.comp continuous_fst))
    · intro p
      exact (hAH p.1).sub ((hBH p.1).smul (by rfl))
    · simpa using h₀
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U, hU, ε, hε, fun t ht c hc => ?_⟩
  have hcV : c ∈ V := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hc)
  exact hUV (show (t, c) ∈ U ×ˢ V from ⟨ht, hcV⟩)

end ANNS.ChapterI
