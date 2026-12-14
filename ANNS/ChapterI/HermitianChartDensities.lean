module

public import ANNS.ChapterI.CompactHermitianComparison
public import ANNS.ChapterI.CompactNormComparison

/-! # Actual Hermitian coordinate norms with positive volume densities

The parameter space can be any compact chart carrier. The fiber maps are
the actual inverse trivializations. Uniform constants are proved by the
unit-sphere comparison, and then converted to sums of squared coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped Bundle Classical

namespace ANNS.HermitianMetric.ContinuousMetric

variable {M X F : Type*} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℂ F B]
    (g : ContinuousMetric F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M)) [MemTrivializationAtlas e]
    (φ : X → e.baseSet) (ρ : X → ℝ)

def coordinateDensityNorm (x : X) (v : F) : ℝ := Real.sqrt (ρ x)*g.coordinateNorm e (φ x) v

omit [CompactSpace X] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem coordinateDensityNorm_continuous (hφ : Continuous φ) (hρ : Continuous ρ) :
    Continuous (fun z : X × F ↦ g.coordinateDensityNorm e φ ρ z.1 z.2) :=
  (Real.continuous_sqrt.comp (hρ.comp continuous_fst)).mul
    ((g.coordinateNorm_continuous e).comp ((hφ.comp continuous_fst).prodMk continuous_snd))

omit [CompactSpace X] [TopologicalSpace X] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem coordinateDensityNorm_zero (x : X) : g.coordinateDensityNorm e φ ρ x 0=0 := by
  rw [coordinateDensityNorm,g.coordinateNorm_zero,mul_zero]

omit [CompactSpace X] [TopologicalSpace X] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem coordinateDensityNorm_pos (hρ : ∀ x,0 < ρ x) (x : X) {v : F} (hv : v ≠ 0) :
    0 < g.coordinateDensityNorm e φ ρ x v :=
  mul_pos (Real.sqrt_pos.mpr (hρ x)) (g.coordinateNorm_pos e (φ x) v hv)

omit [CompactSpace X] [TopologicalSpace X] [FiniteDimensional ℝ F] in
theorem coordinateDensityNorm_smul (x : X) (a : ℝ) (v : F) :
    g.coordinateDensityNorm e φ ρ x (a • v)=|a| * g.coordinateDensityNorm e φ ρ x v := by
  rw [coordinateDensityNorm,g.coordinateNorm_real_smul,coordinateDensityNorm]
  ring

theorem coordinateDensityNorm_equivalent (hφ : Continuous φ) (hρ : Continuous ρ)
    (hρpos : ∀ x,0 < ρ x) :
    ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ x v,
      g.coordinateDensityNorm e φ ρ x v ≤ c*‖v‖ ∧ ‖v‖ ≤ d*g.coordinateDensityNorm e φ ρ x v := by
  have hnorm : Continuous (fun z : X × F ↦ ‖z.2‖) := continuous_snd.norm
  have hnorm0 : ∀ _x : X,‖(0 : F)‖=0 := fun _ ↦ norm_zero
  have hnorms : ∀ (_x : X) (a : ℝ) (v : F),‖a • v‖=|a| * ‖v‖ := by
    intro _ a v
    rw [norm_smul,Real.norm_eq_abs]
  obtain ⟨c,hc,hb⟩ := LocalNormComparison.uniform_bound (g.coordinateDensityNorm e φ ρ) (fun _ v ↦ ‖v‖)
    (g.coordinateDensityNorm_continuous e φ ρ hφ hρ) hnorm
    (g.coordinateDensityNorm_zero e φ ρ) hnorm0 (g.coordinateDensityNorm_smul e φ ρ) hnorms
    (fun _ _ hv ↦ norm_pos_iff.mpr hv)
  obtain ⟨d,hd,hb'⟩ := LocalNormComparison.uniform_bound (fun _ v ↦ ‖v‖) (g.coordinateDensityNorm e φ ρ)
    hnorm (g.coordinateDensityNorm_continuous e φ ρ hφ hρ)
    hnorm0 (g.coordinateDensityNorm_zero e φ ρ) hnorms (g.coordinateDensityNorm_smul e φ ρ)
    (fun x _ hv ↦ g.coordinateDensityNorm_pos e φ ρ hρpos x hv)
  exact ⟨c,d,hc,hd,fun x v ↦ ⟨hb x v,hb' x v⟩⟩

end ANNS.HermitianMetric.ContinuousMetric

namespace ANNS.HermitianCoordinates

theorem supNorm_sq_le_sum (r : ℕ) (v : Fin r → ℂ) : ‖v‖^2 ≤ ∑ a,‖v a‖^2 := by
  have hn : 0 ≤ ∑ a,‖v a‖^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have h : ‖v‖ ≤ Real.sqrt (∑ a,‖v a‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hn]
    exact Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖v b‖) (Finset.mem_univ a)
  simpa only [Real.sq_sqrt hn] using pow_le_pow_left₀ (norm_nonneg _) h 2

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [CompactSpace X] {r : ℕ}
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (e : Trivialization (Fin r → ℂ) (TotalSpace.proj : TotalSpace (Fin r → ℂ) B → M)) [MemTrivializationAtlas e]
    (φ : X → e.baseSet) (ρ : X → ℝ)

theorem density_square_comparison (hφ : Continuous φ) (hρ : Continuous ρ) (hρpos : ∀ x,0 < ρ x) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ x (v : Fin r → ℂ),
      ρ x*(g.coordinateNorm e (φ x) v)^2 ≤ c*∑ a,‖v a‖^2 ∧
      (∑ a,‖v a‖^2) ≤ d*(ρ x*(g.coordinateNorm e (φ x) v)^2) := by
  obtain ⟨c,d,hc,hd,hb⟩ := g.coordinateDensityNorm_equivalent e φ ρ hφ hρ hρpos
  refine ⟨c^2,(r : ℝ)*d^2,by positivity,by positivity,?_⟩
  intro x v
  have he : (g.coordinateDensityNorm e φ ρ x v)^2=ρ x*(g.coordinateNorm e (φ x) v)^2 := by
    rw [HermitianMetric.ContinuousMetric.coordinateDensityNorm,mul_pow,Real.sq_sqrt (hρpos x).le]
  constructor
  · rw [← he]
    by_cases hv : v=0
    · simp [hv,g.coordinateDensityNorm_zero]
    · exact (pow_le_pow_left₀ (g.coordinateDensityNorm_pos e φ ρ hρpos x hv).le (hb x v).1 2).trans
        (by simpa only [mul_pow] using mul_le_mul_of_nonneg_left (supNorm_sq_le_sum r v) (sq_nonneg c))
  · rw [← he]
    calc
      _ ≤ ∑ a : Fin r,(d*g.coordinateDensityNorm e φ ρ x v)^2 :=
        Finset.sum_le_sum (fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v a).trans (hb x v).2) 2)
      _ = _ := by simp; ring

end ANNS.HermitianCoordinates
