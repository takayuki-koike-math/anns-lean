module

public import ANNS.ChapterIII.ProjectionDensity
public import ANNS.ChapterIII.FiberTransfer

/-! # ANNS III.2.99. Apply the area formula on the regular locus with one partition weight -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Bidegree

variable (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    (y : s.domain.space) (w : s.domain.space → ℝ)

def strip : Set s.domain.space :=
  {x | x ∈ s.good ∧ s.project x ∈ (a.coord q).source}

def sheetsOn : Set (Model p) :=
  {z | z ∈ (coord b y).target ∧ (coord b y).symm z ∈ s.strip h a q}

theorem sheets_open : IsOpen (s.sheetsOn h a b q y) :=
  (coord b y).continuousOn_symm.isOpen_inter_preimage (coord b y).open_target
    (s.good.isOpen.inter ((a.coord q).open_source.preimage s.proper.continuous))

theorem sheets_sub : s.sheetsOn h a b q y ⊆ s.patch h a b q y := fun _ hz ↦ ⟨hz.1,hz.2.2⟩

def load (x : s.domain.space) := w x • ψ (a.coord q (s.project x))

theorem sheet_integral {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f)
    (hw : Continuous w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ (coord b y).source) :
    SumIntegral volume (row (s.sheetsOn h a b q y) (s.projection h a b q L y)
      (s.load h a q ψ w ∘ (coord b y).symm))
      (chartIntegral (coord b y) volume (s.density h a b C f.val y) w) := by
  let d (z : Model p) := w ((coord b y).symm z) • s.density h a b C f.val y z
  have hi : IntegrableOn d (coord b y).target volume :=
    chart_weight_integrable volume _ _ (s.density_integrable h a b C f.val y) _ hw hc hs
  have hsub : s.sheetsOn h a b q y ⊆ (coord b y).target := fun _ hz ↦ hz.1
  have he : EqOn d (Slicing.weighted (s.projection h a b q L y)
      (s.load h a q ψ w ∘ (coord b y).symm)) (s.sheetsOn h a b q y) := by
    intro z hz
    unfold d Slicing.weighted
    rw [s.horizontal_density h a b C K q L ψ y hf (s.sheets_sub h a b q y hz),smul_comm]
    rfl
  have hr : chartIntegral (coord b y) volume (s.density h a b C f.val y) w =
      ∫ z in s.sheetsOn h a b q y,d z := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (coord b y).open_target.measurableSet.nullMeasurableSet hsub
    filter_upwards [s.paired_ae b y] with z hz h'
    have hx : s.project ((coord b y).symm z) ∉ (a.coord q).source :=
      fun hx ↦ h'.2 ⟨h'.1,hz h'.1,hx⟩
    exact (congrArg (w ((coord b y).symm z) • ·)
      (s.density_zero h a b C f.val y z (hf.off _ hx))).trans (smul_zero _)
  rw [hr,setIntegral_congr_fun (s.sheets_open h a b q y).measurableSet he]
  exact area (s.sheets_open h a b q y)
    (fun _ hz ↦ s.projection_smooth h a b q L y (s.sheets_sub h a b q y hz))
    ((hi.mono_set hsub).congr_fun he (s.sheets_open h a b q y).measurableSet)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
