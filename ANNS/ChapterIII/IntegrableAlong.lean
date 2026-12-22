module

public import ANNS.ChapterIII.IntegrationPieces

/-! # ANNS III.2.100. The L¹ hypothesis only uses the regular locus, with compact sets allowed to meet the singular set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic

/-- The sets being tested are compact upstairs before the exceptional
set is removed. We integrate only on its complement, the chart of the
regular locus. Frame.J_gram identifies the volume factor with det(M* M). -/
def IntegrableAlong (U : Opens (H n)) (u : H n → WithBot ℝ) : Prop :=
  ∀ (y : s.domain.space) (D : Set (Model p)), IsCompact D → D ⊆ s.patch h a b q y →
    MapsTo (s.view h a b y q) D U →
    let E := D ∩ s.sheetsOn h a b q y
    (∀ᵐ z ∂MeasureTheory.volume.restrict E,
      Frame.J (s.plane h a b q y z) ≠ 0 → u (s.view h a b y q z) ≠ ⊥) ∧
    IntegrableOn (fun z ↦ realValue u (s.view h a b y q z) * Frame.J (s.plane h a b q y z))
      E MeasureTheory.volume

theorem regular_box (y : s.domain.space) {D : Set (Model p)}
    (hd : D ⊆ s.patch h a b q y) :
    MeasureTheory.volume.restrict (D ∩ s.sheetsOn h a b q y) = MeasureTheory.volume.restrict D := by
  apply Measure.restrict_congr_set
  filter_upwards [s.paired_ae b y] with z hz
  exact ⟨fun e ↦ e.1,fun h' ↦ ⟨h',(hd h').1,hz (hd h').1,(hd h').2⟩⟩

variable {u : H n → WithBot ℝ}

theorem regular_admissible (hu : s.IntegrableAlong h a b q U u) (W : Window h a q Ω U)
    (y : s.domain.space) (w : s.domain.space → ℝ)
    (hw : tsupport w ⊆ (coord b y).source) (hc : Continuous w) (hn : ∀ x,0 ≤ w x) :
    (s.piece h a b q W y w hw hc hn).Admissible u := by
  have hh := s.box_patch h a b q W y w hw
  have h₀ := hu y _ (s.box_compact h a b q W y w hw) hh (s.box_maps h a b q W y w hw)
  dsimp only [IntegrableOn] at h₀
  rw [s.regular_box h a b q y hh] at h₀
  exact ⟨h₀.1,h₀.2⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
