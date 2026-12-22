module

public import ANNS.ChapterIII.KodairaPoleIntegral
public import ANNS.ChapterIII.HermitianVolumeRegularity

/-! # ANNS III.2.136. Monotone regularization and the negligible exceptional point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


def step (i : ℕ) : ℂ := Plane.eps i

theorem step_ne (i : ℕ) : step i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Plane.eps_pos i).ne'

theorem step_norm (i : ℕ) : ‖step i‖ = Plane.eps i := by
  rw [step,Complex.norm_real,Real.norm_of_nonneg (Plane.eps_pos i).le]

theorem step_small (i : ℕ) : step i ∈ _root_.Metric.closedBall (0 : ℂ) 1 := by
  rw [_root_.Metric.mem_closedBall,dist_zero_right,step_norm,Plane.eps]
  exact div_le_self (by simp) (by simp)

theorem step_limit : Tendsto step atTop (𝓝 0) := by
  have h : Tendsto Plane.eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h' := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_zero] at h'
  exact h'

theorem decreasing (ha : 0 ≤ α) (p : X) : Antitone (fun i => P.weight α p (step i)) := by
  intro i j hij y
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (P.χ y))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (log_arg (Or.inl (step_ne j)))
    (add_le_add ?_ le_rfl)) ha
  rw [step_norm,step_norm]
  exact pow_le_pow_left₀ (Plane.eps_pos j).le (one_div_le_one_div_of_le
    (by positivity) (by gcongr)) 2

theorem limit_off (hp : p ∈ P.K) (hne : y ≠ p) (α : ℝ) :
    Tendsto (fun i => P.weight α p (step i) y) atTop (𝓝 (P.weight α p 0 y)) := by
  by_cases hy : y ∈ tsupport P.χ
  · have hne' : P.d y ≠ P.d p :=
      fun h => hne (P.d.injOn (P.inside hy) (P.center_in hp) h)
    have hc := (logarithm_joint (t := 0) (Or.inr hne')).continuousAt
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds step_limit))))
  have hzero : P.χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
  simp [weight,hzero]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (Q : PolePatch A (n+1)) {b : A.Pure (n+1)} (g : Fundamental.Metric b)

theorem limit_ae (hp : p ∈ Q.K) (α : ℝ) :
    ∀ᵐ y ∂dV g, Tendsto (fun i => Q.weight α p (step i) y) atTop (𝓝 (Q.weight α p 0 y)) := by
  have h := dV_image g Q.chart (measurableSet_singleton (Q.d p))
    (singleton_subset_iff.mpr (Q.d.map_source (Q.center_in hp)))
  rw [image_singleton,Q.d.left_inv (Q.center_in hp),Measure.restrict_singleton,
    measure_singleton (μ := volume) (Q.d p),zero_smul,lintegral_zero_measure] at h
  have he : ∀ᵐ y ∂dV g,y ≠ p := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    exact h
  exact he.mono fun _ hne => Q.limit_off hp hne α
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
