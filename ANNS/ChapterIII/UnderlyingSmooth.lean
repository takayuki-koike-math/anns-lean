module

public import ANNS.ChapterIII.PureCharts

/-! # ANNS III.2.1. Analytic and underlying real smooth manifold structures -/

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

variable {e d : OpenPartialHomeomorph X (H n)}

theorem transition (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩) :
    Biholomorphic (e.symm.trans d) (d.symm.trans e)
      (e.symm.trans d).source (e.symm.trans d).target := by
  let u := e.symm.trans d
  refine ⟨u.open_source,u.open_target,?_,?_,u.mapsTo,u.symm.mapsTo,
    fun _ hx ↦ u.left_inv hx,fun _ hx ↦ u.right_inv hx⟩
  · exact fun z hz ↦ coord_analytic he hd (identity A) z hz.1 hz.2
  · exact fun z hz ↦ coord_analytic hd he (identity A) z hz.1 hz.2

theorem complex (r : ℕ∞ω) :
    letI := h.charted
    IsManifold 𝓘(ℂ,H n) r X := by
  let := h.charted
  apply isManifold_of_contDiffOn
  intro e d he hd z hz
  exact ((transition ((h.mem_atlas).mp he) ((h.mem_atlas).mp hd)).forward z hz.1).contDiffAt.contDiffWithinAt

theorem real (r : ℕ∞ω) :
    letI := h.charted
    IsManifold 𝓘(ℝ,H n) r X := by
  let := h.charted
  apply isManifold_of_contDiffOn
  intro e d he hd z hz
  have ha := (transition ((h.mem_atlas).mp he) ((h.mem_atlas).mp hd)).forward z hz.1
  exact (ha.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

theorem positive (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩)
    {z : H n} (hz : z ∈ (e.symm.trans d).source) :
    0 < LinearMap.det (fderiv ℝ (e.symm.trans d) z).toLinearMap := by
  have hh := transition he hd
  exact Jacobian.positive_det (hh.forward _ hz).differentiableAt (hh.det_ne hz)

theorem orientation (p q : X) {z : H n} (hz : z ∈ ((h.coord p).symm.trans (h.coord q)).source) :
    0 < LinearMap.det (fderiv ℝ ((h.coord p).symm.trans (h.coord q)) z).toLinearMap :=
  positive (h.admitted p) (h.admitted q) hz

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
