module

public import ANNS.ChapterIII.HolomorphicNative
public import ANNS.ChapterIII.GoodSmooth
public import ANNS.ChapterI.ComplexRealBundle

/-! # ANNS III.2.11. Complex analytic and underlying real smooth vector bundles -/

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

attribute [local instance] linear

variable (h : A.Pure n)

theorem analyticBundle :
    letI := h.charted
    letI := fiberTopology V r
    letI := P.fiberBundle
    letI := P.vectorBundle
    ContMDiffVectorBundle ω (H r) V 𝓘(ℂ,H n) := by
  let := h.charted
  let := fiberTopology V r
  let := P.fiberBundle
  let := P.vectorBundle
  constructor
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
  exact ((h.analytic_iff).mp (P.changeL_good (i := i) (j := j) hx.1 hx.2)).contMDiffWithinAt

variable [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]

theorem smoothBundle :
    letI := h.charted
    letI := fiberTopology V r
    letI := P.fiberBundle
    letI := P.vectorBundle
    letI : VectorBundle ℝ (H r) V := ANNS.ComplexBundle.realVectorBundle
    ContMDiffVectorBundle ∞ (H r) V 𝓘(ℝ,H n) := by
  let := h.charted
  let := fiberTopology V r
  let := P.fiberBundle
  let := P.vectorBundle
  let : VectorBundle ℝ (H r) V := ANNS.ComplexBundle.realVectorBundle
  constructor
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have g : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,H r →L[ℂ] H r) ∞ (P.changeL i j)
      ((P.e i).baseSet ∩ (P.e j).baseSet) :=
    fun _ hx ↦ (h.good_smooth (P.changeL_good (i := i) (j := j) hx.1 hx.2) ∞).contMDiffWithinAt
  apply ((ContinuousLinearMap.restrictScalarsL ℂ (H r) (H r) ℝ ℝ).contMDiff.comp_contMDiffOn
    g).congr
  intro x hx
  exact (ANNS.ComplexBundle.coordChange_restrict (P.e i) (P.e j) hx).symm

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
