module

public import ANNS.ChapterIII.AtlasLinearMaps
public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.TangentJacobian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # ANNS III.2, (139). The actual real and complex tangent coordinate changes -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

def velocity (h : A.Pure n) (p q z : X) : H n →L[ℂ] H n :=
  fderiv ℂ ((h.coord p).symm.trans (h.coord q)) (h.coord p z)

variable {p q z : X}

theorem overlap_mem (hz : z ∈ (h.coord p).source ∩ (h.coord q).source) :
    h.coord p z ∈ ((h.coord p).symm.trans (h.coord q)).source :=
  ⟨(h.coord p).map_source hz.1,by
    change (h.coord p).symm (h.coord p z) ∈ (h.coord q).source
    rw [(h.coord p).left_inv hz.1]
    exact hz.2⟩

theorem analytic (hz : z ∈ (h.coord p).source ∩ (h.coord q).source) :
    AnalyticAt ℂ ((h.coord p).symm.trans (h.coord q)) (h.coord p z) :=
  (transition (h.admitted p) (h.admitted q)).forward _ (h.overlap_mem hz)

theorem velocity_good (hz : z ∈ (h.coord p).source ∩ (h.coord q).source) :
    A.Good (h.velocity p q) z :=
  (good_chart (h.admitted p) hz.1).postcomp (h.analytic hz).fderiv

theorem holomorphic_velocity (p q z : X) :
    letI := h.charted
    letI := h.complex 1
    tangentCoordChange 𝓘(ℂ,H n) p q z = h.velocity p q z := by
  let := h.charted
  let := h.complex 1
  rw [tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem real_velocity (hz : z ∈ (h.coord p).source ∩ (h.coord q).source) :
    letI := h.charted
    letI := h.real 1
    tangentCoordChange 𝓘(ℝ,H n) p q z = (h.velocity p q z).restrictScalars ℝ := by
  let := h.charted
  let := h.real 1
  rw [tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  exact ((h.analytic hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv

theorem velocity_matrix (p q z : X) (v : H n) :
    (Jacobian.hol ((h.coord p).symm.trans (h.coord q)) (h.coord p z)).mulVec v =
      h.velocity p q z v :=
  Jacobian.hol_mulVec _ _ _

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
