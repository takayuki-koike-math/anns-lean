module

public import ANNS.ChapterIII.RegularFieldAgreement
public import ANNS.ChapterIII.IntersectionExactCut

/-! # ANNS III.2, (204). Cutoffs, comparison and Stokes on a compact analytic subset. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3010000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
open ComplexGeometry.AnalyticGeometry.Intersection
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Cutoff)
variable (χ : Cutoff h a A)

/-- Chart coefficients are unchanged near every point of A by a cutoff
equal to one on a neighborhood of A. -/
theorem cut_coord_near (v : Form h a C k) {q : R.space} (hq : q ∈ A) :
    localForm h a C (Cut h a C K χ v).val q =ᶠ[𝓝 (a.coord q q)] localForm h a C v q := by
  have ht := (a.coord q).map_source (a.mem q)
  have he := cut_near h a C K χ v hq
  rw [← (a.coord q).left_inv (a.mem q)] at he
  filter_upwards [((a.coord q).continuousAt_symm ht).eventually he] with z hz
  unfold localForm coordinate
  unfold field at hz
  rw [hz]

theorem coord_add (u v : Test h a C K k) (q : R.space) :
    localForm h a C (u+v).val q (a.coord q q) =
      localForm h a C u.val q (a.coord q q) + localForm h a C v.val q (a.coord q q) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  change localForm h a C (u.val + v.val) q (a.coord q q) = _
  unfold localForm coordinate scalarForm
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← SmoothBundle.CoordinateCover.globalEvaluation_apply,map_add,
    ContinuousAlternatingMap.add_apply]

variable {h a C K}

theorem IsRegularIntegral.coord_agree {T : StrongDual ℂ (Test h a C K (p*2))}
    {C' : Centers h a} {K' : CompactExhaustion R.space}
    {U : StrongDual ℂ (Test h a C' K' (p*2))}
    (ht : IsRegularIntegral h a C K A p T) (hu : IsRegularIntegral h a C' K' A p U)
    {f : Test h a C K (p*2)} {g : Test h a C' K' (p*2)}
    (he : ∀ x ∈ A, localForm h a C f.val x (a.coord x x) =
      localForm h a C' g.val x (a.coord x x)) :
    T f = U g := by
  obtain ⟨ha,_,_⟩ := ht.formula
  refine ht.agree hu fun x hx => he x ?_
  obtain ⟨z,_,rfl⟩ := hx
  exact (support_vanishing ha).le z.property

theorem IsRegularIntegral.cut_stokes {T : StrongDual ℂ (Test h a C K (p.succ*2))}
    (ht : IsRegularIntegral h a C K A p.succ T)
    (u : Form h a C (prior p)) (v : Form h a C (p.succ*2))
    (he : ∀ x ∈ A, localForm h a C v x (a.coord x x) =
      extDeriv (localForm h a C u x) (a.coord x x)) :
    T (Cut h a C K χ v) = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let w := Cut h a C K χ u
  refine Eq.trans (b := T (differential h a C K w)) (ht.coord_agree ht ?_) ?_
  · intro x hx
    rw [(cut_coord_near h a C K χ v hx).eq_of_nhds,he x hx]
    exact ((cut_coord_near h a C K χ u hx).extDeriv_eq).symm.trans
      (differential_coord h a C K w x ((a.coord x).map_source (a.mem x))).symm
  have hc : ∀ j,currentD (p := prior p) C K j T = 0 := ht.closed
  have hz := DFunLike.congr_fun (hc 1) w
  rw [currentD_apply] at hz
  simp at hz
  exact hz

end ANNS.ChapterIII.RegularIntegration

