module

public import ANNS.ChapterIII.WeightedTransport
public import ANNS.ChapterIII.TransportAtlasCurrents

/-! # ANNS III.2.100. The overlap comparison for actual chart regions and local representatives of the same positive current -/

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

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

open Atlas.Potential

abbrev patchRegion (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    (W : Opens R.space) : Opens (H n) := region ⟨n,a.coord q⟩ W

variable {L O : Opens R.space}

theorem region_overlap (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hs : (L : Set R.space) ⊆ (a.coord q).source)
    (ht : (L : Set R.space) ⊆ (a.coord q').source) :
    Overlap h a q q' (patchRegion h a q L) (patchRegion h a q' L) := by
  exact ⟨fun _ hz ↦ ⟨hz.1,ht hz.2⟩,fun _ hz ↦ ⟨hz.1,hs hz.2⟩,
    Atlas.Potential.change (a.admitted q) (a.admitted q') hs ht⟩

theorem wedge_on_regions (hi : O ≤ L)
    (hs : (L : Set R.space) ⊆ (a.coord q).source)
    (ht : (L : Set R.space) ⊆ (a.coord q').source)
    (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    {u v : R.space → WithBot ℝ}
    (hu : Valid h.chart.atlas L u) (hv : Valid h.chart.atlas L v)
    (he : ∀ x ∈ L,SameAt h.chart.atlas x u v)
    {S : Field (Current (patchRegion h a q O)) n}
    {T : Field (Current (patchRegion h a q' O)) n}
    (hS : IsWedge h a C K q T₀ (patchRegion h a q L) (patchRegion h a q O)
      (u ∘ (a.coord q).symm) S)
    (hT : IsWedge h a C K q' T₀ (patchRegion h a q' L) (patchRegion h a q' O)
      (v ∘ (a.coord q').symm) T)
    (hd : Descent (patchRegion h a q' L) (v ∘ (a.coord q').symm) G) :
    S = pullCurrent (region_overlap (h := h) (a := a) (q := q) (q' := q') (L := O)
      (fun _ hx ↦ hs (hi hx)) (fun _ hx ↦ ht (hi hx))).transition T := by
  apply hS.glued (region_overlap h a (L := O) (fun _ hx ↦ hs (hi hx))
    (fun _ hx ↦ ht (hi hx))) (region_overlap (h := h) (a := a) hs ht) hT hd h₀ hp
    (hu.local (a.admitted q)) (hv.local (a.admitted q'))
  exact Atlas.Potential.change_current hu hv (a.admitted q) (a.admitted q') hs ht he

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
