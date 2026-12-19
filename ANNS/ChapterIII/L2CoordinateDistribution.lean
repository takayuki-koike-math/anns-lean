module

public import ANNS.ChapterIII.CoefficientTestEstimate

/-! # ANNS III.2.119. From Hilbert sections to coefficient distributions, continuously on each test -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

variable (a : P.Inside ⊤) (i : Slot a.val.dim r p q)
    {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

theorem Represents.diff_coord (hu : Represents g h u f) (hv : Represents g h v w) :
    coeffDistribution g h a (fun x ↦ f x - w x) i =
    coeffDistribution g h a f i - coeffDistribution g h a w i := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [sub_apply,(hu.sub g h hv).coeffDistribution_apply g h a i,
    hu.coeffDistribution_apply g h a i,hv.coeffDistribution_apply g h a i,
    ← integral_sub (regular_integrable _ (hu.coefficient_L1 g h a i) φ)
      (regular_integrable _ (hv.coefficient_L1 g h a i) φ)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ a.val.domain
  · simp [fieldCoeff,hz,map_sub,sub_mul]
  simp [φ.zero_on_compl hz]

theorem Represents.eq_coord (hu : Represents g h u f) (hv : Represents g h u w) :
    coeffDistribution g h a f i = coeffDistribution g h a w i := by
  apply sub_eq_zero.mp
  rw [← hu.diff_coord g h a i hv]
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨D,_,hd⟩ := coeff_bound g h a i φ
  have H := hd _ _ (hu.sub g h hv)
  rw [sub_self,norm_zero,mul_zero] at H
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

theorem Represents.scale_coord (hu : Represents g h u f) (c : ℂ) :
    coeffDistribution g h a (fun x ↦ c • f x) i = c • coeffDistribution g h a f i := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [smul_apply,(hu.smul g h c).coeffDistribution_apply g h a i,
    hu.coeffDistribution_apply g h a i,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ a.val.domain
  · simp [fieldCoeff,hz,mul_assoc]
  simp [φ.zero_on_compl hz]

def coordinateDistr : L2Forms g h p q →ₗ[ℂ] Current a.val.domain where
  toFun u := coeffDistribution g h a (sectionOf g h u) i
  map_add' u v := by
    apply sub_eq_iff_eq_add.mp
    rw [← Represents.diff_coord g h a i (sectionOf_rep g h (u+v)) (sectionOf_rep g h v)]
    have hs := Represents.sub g h (sectionOf_rep g h (u+v)) (sectionOf_rep g h v)
    rw [add_sub_cancel_right] at hs
    exact hs.eq_coord g h a i (sectionOf_rep g h u)
  map_smul' c u := by
    rw [← Represents.scale_coord g h a i (sectionOf_rep g h u)]
    exact Represents.eq_coord g h a i (sectionOf_rep g h _) ((sectionOf_rep g h u).smul g h c)

theorem coordinateDistr_apply (hu : Represents g h u f) :
    coordinateDistr g h a i u = coeffDistribution g h a f i :=
  Represents.eq_coord g h a i (sectionOf_rep g h u) hu

theorem coord_continuous (φ : Test a.val.domain) :
    Continuous fun u ↦ coordinateDistr g h a i u φ := by
  let L : L2Forms g h p q →ₗ[ℂ] ℂ :=
    ⟨⟨fun u ↦ coordinateDistr g h a i u φ,fun u v ↦ by rw [map_add]; rfl⟩,
      fun c u ↦ DFunLike.congr_fun (map_smul (coordinateDistr g h a i) c u) φ⟩
  obtain ⟨D,_,hd⟩ := coeff_bound g h a i φ
  exact (L.mkContinuous D (fun u ↦ hd u _ (sectionOf_rep g h u))).continuous

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
