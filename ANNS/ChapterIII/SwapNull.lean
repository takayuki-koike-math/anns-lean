module

public import ANNS.ChapterIII.SwapInducedGram

/-! # ANNS III.2.100. Transfer of exceptional null sets under the inverse smooth change of regular parameters -/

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
variable (t : Source R A) (c : t.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]
    (x : s.domain.space) (y : t.domain.space) {z : Model p}
    {u : H n → WithBot ℝ}

theorem ae_swap {P : Model p → Prop} (hp : ∀ᵐ y ∂MeasureTheory.volume,P y) :
    ∀ᵐ z ∂MeasureTheory.volume,z ∈ (s.swap b t c x y).source →
      P (s.swap b t c x y z) := by
  let e := s.swap b t c x y
  let B := e.target ∩ {w | ¬ P w}
  have hb : MeasureTheory.volume B = 0 :=
    measure_mono_null inter_subset_right (ae_iff.mp hp)
  have hd : DifferentiableOn ℝ e.symm B := fun _ h' ↦
    (t.swap_differentiable c s b y x h'.1).differentiableWithinAt
  apply ae_iff.mpr
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hd hb)
  intro z hz
  obtain ⟨hs,hn⟩ := not_imp.mp hz
  exact ⟨e z,⟨e.map_source hs,hn⟩,e.left_inv hs⟩

def fromBox (D : Set (Model p)) :=
  (s.swap b t c x y).source ∩ s.swap b t c x y ⁻¹' D

theorem fromBox_measurable {D : Set (Model p)} (hd : IsCompact D) :
    MeasurableSet (s.fromBox b t c x y D) := by
  let e := s.swap b t c x y
  have he : s.fromBox b t c x y D = e.source \ (e.source ∩ e ⁻¹' Dᶜ) := by
    ext z
    simp only [fromBox,mem_inter_iff,Set.mem_sdiff,mem_preimage,mem_compl_iff,e]
    tauto
  rw [he]
  exact e.open_source.measurableSet.diff
    (e.continuousOn.isOpen_inter_preimage e.open_source hd.isClosed.isOpen_compl).measurableSet

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
