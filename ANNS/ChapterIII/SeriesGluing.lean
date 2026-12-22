module

public import ANNS.ChapterIII.SeriesTransport

/-! # ANNS III.2.100. Global compatibility of the local restrictions, for any choice of potentials. -/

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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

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
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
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

structure WedgePatch (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)
    (T₀ : StrongDual ℂ (Test h a C K (p*2))) (P : Data h.chart.atlas) (x : R.space) where
  domain : Opens R.space
  center : x ∈ domain
  source : (domain : Set R.space) ⊆ (a.coord x).source
  sub : domain ≤ P.domain x
  form : Field (Current (patchRegion h a x domain)) n
  positive : ClosedRestriction p form
  formula : ∃ U, IsWedge h a C K x T₀ U (patchRegion h a x domain)
    (P.function x ∘ (a.coord x).symm) form


variable {y : R.space}

def CompatiblePatches (M : WedgePatch h a C K T₀ P x) (N : WedgePatch h a C K T₀ P' y) :
    Prop := ∀ (L : Opens R.space) (hi : L ≤ M.domain) (hj : L ≤ N.domain),
      PotentialCurrent.restrict (region_le ⟨n,a.coord x⟩ hi) M.form =
        pullCurrent (region_overlap h a (q := x) (q' := y) (L := L)
          (fun _ hz ↦ M.source (hi hz)) (fun _ hz ↦ N.source (hj hz))).transition
            (PotentialCurrent.restrict (region_le ⟨n,a.coord y⟩ hj) N.form)

theorem WedgePatch.compatible (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (he : P.toGlobal = P'.toGlobal)
    (M : WedgePatch h a C K T₀ P x) (N : WedgePatch h a C K T₀ P' y) :
    CompatiblePatches M N := by
  intro L hi hj
  obtain ⟨_,hm⟩ := M.formula
  obtain ⟨_,hn⟩ := N.formula
  exact global_compatibility h₀ hp he hi hj
    (fun _ hz ↦ M.source (hi hz)) (fun _ hz ↦ N.source (hj hz))
    (hi.trans M.sub) (hj.trans N.sub) hm hn


end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
