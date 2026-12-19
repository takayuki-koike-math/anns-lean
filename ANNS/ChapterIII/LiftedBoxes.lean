module

public import ANNS.ChapterIII.SwapNull

/-! # ANNS III.2.100. A finite cover of a compact regular trace by compact boxes of another resolution -/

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

variable (W : Window h a q Ω U) (P : t.Weights c (t.overWindow h a q W))

theorem in_box (hz : z ∈ (s.param b x).target)
    (hs : z ∈ s.patch h a b q x) (hm : s.view h a b x q z ∈ W.base) :
    letI := charted c
    ∃ i,z ∈ s.fromBox b t c x (P.chart i)
      (t.boxOver h a c q W (P.chart i) (P.weight i)) := by
  let := charted c
  let w := (s.param b x).symm z
  have hw : t.lift w ∈ t.overWindow h a q W := by
    change t.project (t.lift w) ∈ (a.coord q).symm '' W.base
    rw [t.project_lift,s.param_image b x hz]
    exact ⟨_,hm,(a.coord q).left_inv hs.2⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((P.sum_eq_one _ hw).trans_ne one_ne_zero)
  have hi' := subset_tsupport (P.weight i) hi
  exact ⟨i,⟨hz,(t.param_source c (P.chart i) w).mpr (P.subordinate i hi')⟩,
    t.lift w,⟨hw,hi'⟩,rfl⟩

def compactView {D : Set (Model p)}
    (hc : IsCompact D) (hs : D ⊆ s.patch h a b q x) (hm : MapsTo (s.view h a b x q) D U) :
    Window h a q ⊥ U where
  base := s.view h a b x q '' D
  compact := hc.image_of_continuousOn (fun _ hz ↦
    (s.view_diff h a b x q (hs hz).1 (hs hz).2).continuousAt.continuousWithinAt)
  inner := empty_subset _
  outer := hm.image_subset
  chart := image_subset_iff.mpr fun _ hz ↦ (a.coord q).map_source (hs hz).2

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
