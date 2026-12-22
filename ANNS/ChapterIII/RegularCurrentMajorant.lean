module

public import ANNS.ChapterIII.RegularIntegralTheorem
public import ANNS.ChapterIII.GlobalTestMajorant

/-! # ANNS III.2.103. Absolute mass comparison on the regular part, using a single global test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3770000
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
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Controls global_majorant)

namespace Param

variable (f g : Test h a C K (p*2)) (he : ∀ x, Controls h a C K p f g x)

include he in
theorem density_majorant (y : s.domain.space) (z : Model p) (hz : z ∈ (coord b y).target) :
    ‖s.density h a b C f.val y z‖ ≤ (s.density h a b C g.val y z).re := by
  rw [s.density_complex h a b C y _ f.val hz (a.mem _),
      s.density_complex h a b C y _ g.val hz (a.mem _)]
  exact he _ _

include he in
theorem absolute_majorant (P : Division (coord b)) (i : P.Index) :
    s.absolute h a b C P.point P.weight f.val i ≤
      (s.term h a b C P.point P.weight g.val i).re := by
  have hi (v : Test h a C K (p*2)) := P.weights.weighted_integrable
    (b := s.densities h a b C P.point v.val)
    (fun j => s.density_integrable h a b C v.val (P.point j)) i
  apply le_trans _ (integral_re (hi g)).le
  apply integral_mono_ae (hi f).norm (hi g).re
  filter_upwards [ae_restrict_mem (coord b (P.point i)).open_target.measurableSet] with z hz
  change ‖P.weight i _ • s.density h a b C f.val (P.point i) z‖ ≤
    (P.weight i _ • s.density h a b C g.val (P.point i) z).re
  rw [norm_smul,Real.norm_of_nonneg (P.weights.nonneg i _),Complex.smul_re,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (s.density_majorant h a b C K f g he _ z hz)
    (P.weights.nonneg i _)

include he in
theorem current_majorant :
    ‖s.current h a b C K ha hp f‖ ≤ (s.current h a b C K ha hp g).re := by
  let P := s.division b
  apply (s.computes h a b C K P ha hp f).2.norm_le_of_bounded
    (Complex.hasSum_re (s.computes h a b C K P ha hp g).2)
  exact fun i => (s.norm_term h a b C P.point P.weight f.val i).trans
    (s.absolute_majorant h a b C K f g he P i)

end Param

theorem uniform_majorant (f : Test h a C K (p*2)) :
    ∃ g : Test h a C K (p*2), Strong h a C p g.val ∧
      ∀ (A : Set R.space) (T : StrongDual ℂ (Test h a C K (p*2))),
        IsRegularIntegral h a C K A p T → ‖T f‖ ≤ (T g).re := by
  obtain ⟨g,hg,he⟩ := global_majorant h a C K f
  refine ⟨g,hg,fun A T ht => ?_⟩
  obtain ⟨ha,hp,_⟩ := ht.formula
  rw [ht.eq_integral ha hp]
  exact (regularParam (example_2_31_i h) ha).current_majorant h a
    (regular_pure (example_2_31_i h) ha hp) C K ha hp f g he

end ANNS.ChapterIII.RegularIntegration
