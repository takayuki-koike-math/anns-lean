module

public import ANNS.ChapterIII.DisplayMassIdentity

/-! # ANNS III.2.119. Every coordinate distribution paired with a test is bounded in the L² norm -/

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

variable (a : P.Inside ⊤)

theorem coeff_bound (i : Slot a.val.dim r p q) (φ : Test a.val.domain) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ (u : L2Forms g h p q) (f : ∀ x,Fibre g h p q x), Represents g h u f →
      ‖coeffDistribution g h a f i φ‖ ≤ D * ‖u‖ := by
  let S := tsupport (⇑φ)
  have hs : IsCompact S := φ.hasCompactSupport.isCompact
  have he : S ⊆ a.val.domain := φ.tsupport_subset
  obtain ⟨C,hc,hC⟩ := display_bound g h a p q hs he
  let v := MeasureTheory.volume.restrict S
  let L := Real.sqrt (∫ z, ‖φ z‖ ^ 2 ∂v)
  have hl : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨Real.sqrt C * L,mul_nonneg (Real.sqrt_nonneg _) hl,fun u f hu ↦ ?_⟩
  let F := fieldCoeff g h a f i
  have ha : MemLp F 2 v := hu.coefficient_L2 g h a i hs he
  have hb : MemLp (⇑φ) 2 v := (φ.continuous.memLp_of_hasCompactSupport
    (μ := MeasureTheory.volume) (p := 2) φ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (μ := v) (f := F) (g := ⇑φ) (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hcs
  have heq : coeffDistribution g h a f i φ = ∫ z,F z * φ z ∂v := by
    rw [hu.coeffDistribution_apply g h a i]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  refine hcs.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC u f hu i)) hl).trans ?_)
  rw [Real.sqrt_mul hc,Real.sqrt_sq (norm_nonneg _)]
  exact le_of_eq (mul_right_comm _ _ _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
