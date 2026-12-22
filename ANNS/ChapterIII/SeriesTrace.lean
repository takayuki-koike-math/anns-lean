module

public import ANNS.ChapterIII.SeriesFormula
public import ANNS.ChapterIII.RegularAbsoluteConvergence
public import ANNS.ChapterIII.RegularPartition
public import ANNS.ChapterIII.PositiveTestRestriction

/-! # ANNS III.2.100. Recover the unweighted volume from the trace form on a slightly larger chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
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
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param


variable (P : Division (coord b))

def part (i : P.Index) : Piece p n :=
  s.piece h a b q W (P.point i) (P.weight i) (P.weights.inside i)
    (P.weights.continuous i) (P.weights.nonneg i) (P.weights.compact i)

theorem part_maps (i : P.Index) :
    MapsTo (s.part h a b q W P i).F (s.part h a b q W P i).box W.base :=
  s.box_maps h a b q W (P.point i) (P.weight i) (P.weights.inside i)

theorem trace_le {φ : Bidegree.Test D} (hφ : ∀ z ∈ W.base,φ z = 1)
    {f : Test h a C K (p*2)}
    (he : Extension h a C K q (φ ⊗ₜ[ℂ] Frame.traceForm p n) f) (i : P.Index) :
    (s.part h a b q W P i).volumeTerm (fun _ => 1) ≤
      s.absolute h a b C P.point P.weight f.val i := by
  let Q := s.part h a b q W P i
  let y := P.point i
  let e := coord b y
  let F (z : Model p) := P.weight i (e.symm z) • s.density h a b C f.val y z
  have hi : IntegrableOn F e.target volume := chart_weight_integrable volume e
    _ (s.density_integrable h a b C f.val y) (P.weight i)
    (P.weights.continuous i) (P.weights.compact i) (P.weights.inside i)
  have hp := s.box_patch h a b q W y (P.weight i) (P.weights.inside i)
  change Q.volumeTerm (fun _ => 1) ≤ ∫ z in e.target, ‖F z‖
  have hvol : Q.volumeTerm (fun _ => 1) = ∫ z in Q.box, ‖F z‖ := by
    rw [Piece.volumeTerm_eq]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem Q.compact.measurableSet] with z hz
    unfold F
    rw [s.extension_density h a b C K q y he (hp hz),Complex.real_smul,
      Frame.ev_simple,hφ (s.view h a b y q z) (s.part_maps h a b q W P i hz),one_smul]
    rw [Piece.coeff,Complex.ofReal_one,mul_one]
    rfl
  rw [hvol]
  exact setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hz => (hp hz).1)

end Param

end ANNS.ChapterIII.RegularIntegration
