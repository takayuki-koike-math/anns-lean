module

public import ANNS.ChapterIII.SeriesBox
public import ANNS.ChapterIII.RegularDensityBound
public import ANNS.ChapterIII.PieceFormula

/-! # ANNS III.2.100. Each weighted chart integral computes exactly one term of the regular integral. -/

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

theorem extension_supported {η : Field (Bidegree.Test Ω) n}
    {f : Test h a C K (p*2)} (he : Extension h a C K q η f) :
    ∀ y z, z ∈ (coord b y).target → (coord b y).symm z ∉ s.overWindow h a q W →
      s.density h a b C f.val y z = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  intro y z _ ht
  apply s.density_zero h a b C
  change scalarForm C f.val = ChartTest.extend (a.coord q) (Frame.form (p*2) η) at he
  unfold field
  rw [he]
  exact ChartTest.supported _ _ (fun hm ↦ ht
    (Set.image_mono ((Frame.support_form η).2.trans W.inner) hm))

theorem extension_density {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) {z : Model p} (hz : z ∈ s.patch h a b q y) :
    s.density h a b C f.val y z =
      Frame.sample (s.plane h a b q y z) (Frame.ev (s.view h a b y q z) η) := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have hi : localForm h a C f.val q (s.view h a b y q z) =
      Frame.form (p*2) η (s.view h a b y q z) := by
    change scalarForm C f.val = ChartTest.extend (a.coord q) (Frame.form (p*2) η) at he
    change coordinate (a.coord q) (scalarForm C f.val) _ = _
    rw [he]
    exact ChartTest.extend_coord _ (a.orientedCover.smooth q) _ ((a.coord q).map_source hz.2)
  rw [s.density_complex h a b C y q f.val hz.1 hz.2,hi,Frame.sample_apply]
  rfl

theorem piece_formula (hw : tsupport w ⊆ (coord b y).source) (hc : Continuous w)
    (hn : ∀ x,0 ≤ w x) (htw : HasCompactSupport w) {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    let Q := s.piece h a b q W y w hw hc hn htw
    chartIntegral (coord b y) volume (s.density h a b C f.val y) w =
      Q.integral Q.one η := by
  intro Q
  let d (z : Model p) := w ((coord b y).symm z) • s.density h a b C f.val y z
  have hu := s.box_patch h a b q W y w hw
  have hh : chartIntegral (coord b y) volume (s.density h a b C f.val y) w =
      ∫ z in Q.box,d z := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (coord b y).open_target.measurableSet.nullMeasurableSet (fun _ hz ↦ (hu hz).1)
    filter_upwards with z hz
    by_cases hv : w ((coord b y).symm z) = 0
    · simp [hv]
    have ht : (coord b y).symm z ∉ s.overWindow h a q W :=
      fun ht ↦ hz.2 ⟨_,⟨ht,subset_tsupport w hv⟩,(coord b y).right_inv hz.1⟩
    exact (congrArg (w ((coord b y).symm z) • ·)
      (s.extension_supported h a b C K q W he y z hz.1 ht)).trans (smul_zero _)
  rw [hh]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem Q.compact.measurableSet] with z hz
  unfold d
  rw [s.extension_density h a b C K q y he (hu hz),Complex.real_smul]
  change _ = Q.atPoint (fun _ ↦ 1) η z
  rw [Piece.atPoint,Complex.ofReal_one,mul_one]
  rfl

end Param

end ANNS.ChapterIII.RegularIntegration
