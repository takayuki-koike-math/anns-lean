module

public import ANNS.ChapterIII.WedgeOnRegions
public import ANNS.ChapterIII.GluingSingularRestriction
public import ANNS.ChapterIII.WedgeRestriction
public import ANNS.ChapterIII.AtlasCurrentData

/-! # ANNS III.2.100. Compatibility on the entire intersection for arbitrary representatives of a global current -/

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
variable {P P' : Data h.chart.atlas} {L O O' : Opens R.space} {w w' : R.space}

theorem global_compatibility (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (he : P.toGlobal = P'.toGlobal)
    (hi : L ≤ O) (hj : L ≤ O')
    (hs : (L : Set R.space) ⊆ (a.coord q).source)
    (ht : (L : Set R.space) ⊆ (a.coord q').source)
    (hl : L ≤ P.domain w) (hl' : L ≤ P'.domain w')
    {S : Field (Current (patchRegion h a q O)) n}
    {T : Field (Current (patchRegion h a q' O')) n}
    (hS : IsWedge h a C K q T₀ U (patchRegion h a q O)
      (P.function w ∘ (a.coord q).symm) S)
    (hT : IsWedge h a C K q' T₀ V (patchRegion h a q' O')
      (P'.function w' ∘ (a.coord q').symm) T) :
    PotentialCurrent.restrict (region_le ⟨n,a.coord q⟩ hi) S =
      pullCurrent (region_overlap h a hs ht).transition
        (PotentialCurrent.restrict (region_le ⟨n,a.coord q'⟩ hj) T) := by
  have hu := (P.valid w).mono hl
  have hv := (P'.valid w').mono hl'
  refine (hS.mono (region_le ⟨n,a.coord q⟩ hi)).overlap (region_overlap h a hs ht)
    (hT.mono (region_le ⟨n,a.coord q'⟩ hj)) h₀ hp (hu.local (a.admitted q)) (hv.local (a.admitted q')) ?_
  exact Atlas.Potential.change_current hu hv (a.admitted q) (a.admitted q') hs ht
    (fun z hz ↦ (global_eq.mp he).on_overlap w w' z (hl hz) (hl' hz))

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
