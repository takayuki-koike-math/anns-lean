module

public import ANNS.ChapterIII.RegularIntegralCurrent
public import ANNS.ChapterIII.IntegrationCharacterization
public import ANNS.ChapterIII.IntegrationMeasures

/-! # ANNS III.2.96. Support and bidegree of the directly defined regular current. -/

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

namespace Param

theorem current_sum (P : Division (coord b)) (f : Test h a C K (p*2)) :
    s.current h a b C K ha hp f =
      ∑' i, chartIntegral (coord b (P.point i)) volume
        (s.density h a b C f.val (P.point i)) (P.weight i) :=
  (s.computes h a b C K P ha hp f).2.tsum_eq.symm

theorem current_zero (f : Test h a C K (p*2))
    (hf : ∀ y, ∀ z ∈ (coord b y).target, s.density h a b C f.val y z = 0) :
    s.current h a b C K ha hp f = 0 := by
  let P := s.division b
  rw [s.current_sum h a b C K ha hp P f]
  refine (tsum_congr (g := fun _ : P.Index => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  unfold chartIntegral
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (coord b (P.point i)).open_target.measurableSet] with z hz
  rw [hf _ _ hz,smul_zero]
  rfl

theorem regular_support :
    supportedOn h a C K (regularPart R A) (p * 2) (s.current h a b C K ha hp) := by
  intro f hf
  exact s.current_zero h a b C K ha hp f fun y z _ =>
    s.density_zero h a b C f.val y z (hf _ (s.mem _))

theorem support_subset : supportedOn h a C K A (p * 2) (s.current h a b C K ha hp) := by
  intro f hf
  exact s.current_zero h a b C K ha hp f fun y z _ =>
    s.density_zero h a b C f.val y z (hf _ (s.mem_set ha _))

theorem current_compact (hc : IsCompact A) :
    compactSupport h a C K (p*2) (s.current h a b C K ha hp) :=
  ⟨⟨A,hc⟩,s.support_subset h a b C K ha hp⟩

theorem density_frame (g : Form h a C (p * 2)) (y : s.domain.space) (z : Model p)
    (hz : z ∈ (coord b y).target) :
    ∃ L : H p →L[ℂ] H n,s.density h a b C g y z =
      atPoint h a C g (s.project ((coord b y).symm z)) (fun i ↦ L (Frame.paired p i)) :=
  ⟨_,s.density_complex h a b C y _ g hz (a.mem _)⟩

theorem current_other_type {r t : ℕ} (hd : (p,p) ≠ (r,t))
    (f : Test h a C K (p * 2)) (hf : HasType h a C r t f.val) :
    s.current h a b C K ha hp f = 0 := by
  apply s.current_zero h a b C K ha hp f
  intro y z hz
  obtain ⟨L,he⟩ := s.density_frame h a b C f.val y z hz
  obtain ⟨v,hv,hw⟩ := hf (s.project ((coord b y).symm z))
  rw [he,hw,Frame.other_degree L hv hd]

theorem current_type (hle : p ≤ n) :
    PureCurrent h a C K (n-p) (n-p) (p * 2) (s.current h a b C K ha hp) := by
  refine ⟨by omega,?_⟩
  intro r t _ hd f hf
  refine s.current_other_type h a b C K ha hp ?_ f hf
  rintro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hd (Prod.ext (by dsimp; omega) (by dsimp; omega))

end Param

end ANNS.ChapterIII.RegularIntegration

