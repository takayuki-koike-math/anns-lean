module

public import ANNS.ChapterIII.SmoothComparison

/-! # ANNS III.2.11. Analytic coefficients in the underlying charted space -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {u : X → E}

theorem analytic_iff :
    letI := h.charted
    A.Good u x ↔ ContMDiffAt 𝓘(ℂ,H n) 𝓘(ℂ,E) ω u x := by
  let := h.charted
  rw [_root_.contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  refine ⟨fun g ↦ ⟨g.continuousAt,((Atlas.good_iff (h.admitted x) (h.mem x)).mp
    g).contDiffAt⟩,fun g ↦ ?_⟩
  exact (Atlas.good_iff (h.admitted x) (h.mem x)).mpr g.2.analyticAt

theorem good_smooth [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (g : A.Good u x)
    (l : ℕ∞ω) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,E) l u x := by
  let := h.charted
  have hg := (Atlas.good_iff (h.admitted x) (h.mem x)).mp g
  exact _root_.contMDiffAt_iff.mpr ⟨g.continuousAt,
    (hg.contDiffAt.restrict_scalars ℝ).contDiffWithinAt⟩

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
