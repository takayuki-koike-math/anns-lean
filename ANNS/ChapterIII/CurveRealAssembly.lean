module

public import ANNS.ChapterIII.CurveAmbientCoordinates

/-! # ANNS III.2.142, (198)–(199). Real scalar forms assembled on an arbitrary smooth atlas -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass


open Bundle ManifoldExteriorDerivative ChartScalarReconstruction
open scoped Manifold ContDiff

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {k : ℕ}
    (c : M → OpenPartialHomeomorph M E)
    (hc : ∀ x,c x ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hx : ∀ x,x ∈ (c x).source)
    (t : M → E → E [⋀^Fin k]→L[ℝ] ℂ)
    (ht : ∀ x, ContDiffOn ℝ ∞ (t x) (c x).target)
    (e : ∀ q x,∀ z ∈ ((c q).symm.trans (c x)).source,t q z =
      (t x ((c q).symm.trans (c x) z)).compContinuousLinearMap
        (fderiv ℝ ((c q).symm.trans (c x)) z))

def assembled : Section (E:=E) (M:=M) k := fun x => reconstruct (c x) (t x) x

include hc hx e in
theorem assembled_read (q : M) {z : E} (hz : z ∈ (c q).target) :
    coordinate (c q) (assembled c t) z = t q z := by
  let x := (c q).symm z
  have hu : z ∈ ((c q).symm.trans (c x)).source := ⟨hz,hx x⟩
  change coordinate (c q) (reconstruct (c x) (t x)) z = _
  rw [coordinate_transition _ _ (hc q) (hc x) _ hu,
    coordinate_section (c x) (hc x) _ (show (c q).symm.trans (c x) z ∈ (c x).target
      from (c x).map_source (hx x))]
  exact (e q x z hu).symm

include hc hx ht e in
theorem assembled_smooth (d : OpenPartialHomeomorph M E)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (coordinate d (assembled c t)) d.target := by
  intro z hz
  let q := d.symm z
  let g := d.symm.trans (c q)
  have hu : z ∈ g.source := ⟨hz,hx q⟩
  have hm : MapsTo g g.source (c q).target := fun _ h => (c q).map_source h.2
  have ha : ContDiffOn ℝ ∞ (coordinate d (assembled c t)) g.source := by
    apply (FormPullback.pullback_smooth g (t q) g.open_source
      (SmoothChartLocalLp.transition_smooth d (c q) hd (hc q)) (ht q) hm).congr
    intro y hy
    rw [coordinate_transition d (c q) hd (hc q) _ hy,
      assembled_read c hc hx t e q (hm hy)]
    rfl
  exact (ha.contDiffAt (g.open_source.mem_nhds hu)).contDiffWithinAt

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def assembledForm : ManifoldSimplexCurrents.SmoothForms (m:=k) C :=
  ofScalarSection C (assembled c t)
    (fun i => assembled_smooth c hc hx t ht e (C.chart i) (C.modelCover.chart_smooth i))

theorem assembled_form_read (q : M) {z : E} (hz : z ∈ (c q).target) :
    coordinate (c q) (ManifoldSimplexCurrents.scalarForm C
      (assembledForm c hc hx t ht e C)) z = t q z := by
  rw [assembledForm,scalarForm_ofScalarSection]
  exact assembled_read c hc hx t e q hz


end ANNS.ChapterIII.ComplexGeometry.CurveMass