module

public import ANNS.ChapterIII.ResolutionMassInvariant
public import ANNS.ChapterIII.WedgeGlobalCompatibility

/-! # ANNS III.2.100. Local integrability along an analytic set is a property of a global positive current -/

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
variable {s b} {P P' : Data h.chart.atlas} {w w' : R.space} {L O : Opens R.space}
    {t : Source R A} {c : t.smooth.chart.atlas.Pure p}

def AlongAt (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p) (P : Data h.chart.atlas) (x : R.space) : Prop :=
  ∃ q w : R.space,∃ L : Opens R.space, x ∈ L ∧ L ≤ P.domain w ∧
    (L : Set R.space) ⊆ (a.coord q).source ∧
    s.IntegrableAlong h a b q (patchRegion h a q L) (P.function w ∘ (a.coord q).symm)

theorem AlongAt.representative (hx : s.AlongAt h a b P x)
    (he : P.toGlobal = P'.toGlobal) (hq : x ∈ (a.coord q').source)
    (hw : x ∈ P'.domain w') (t : Source R A) (c : t.smooth.chart.atlas.Pure p) :
    ∃ L : Opens R.space, x ∈ L ∧ L ≤ P'.domain w' ∧
      (L : Set R.space) ⊆ (a.coord q').source ∧
      t.IntegrableAlong h a c q' (patchRegion h a q' L) (P'.function w' ∘ (a.coord q').symm) := by
  obtain ⟨q,w,L,hl,hi,hs,hm⟩ := hx
  let O : Opens R.space := (L ⊓ P'.domain w') ⊓
    ⟨(a.coord q').source,(a.coord q').open_source⟩
  have hi' : O ≤ L := fun _ hz ↦ hz.1.1
  have hj : O ≤ P'.domain w' := fun _ hz ↦ hz.1.2
  have ho : (O : Set R.space) ⊆ (a.coord q).source := fun _ hz ↦ hs (hi' hz)
  have ho' : (O : Set R.space) ⊆ (a.coord q').source := fun _ hz ↦ hz.2
  refine ⟨O,⟨⟨hl,hw⟩,hq⟩,hj,ho',?_⟩
  have hu := (P.valid w).mono (hi'.trans hi)
  have hv := (P'.valid w').mono hj
  have hch := Atlas.Potential.change_current hu hv (a.admitted q) (a.admitted q') ho ho'
    (fun z hz ↦ (global_eq.mp he).on_overlap w w' z (hi (hi' hz)) (hj hz))
  apply t.mass_transfer h a c q' s b
  exact (integrableAlong_iff (region_overlap h a ho ho')
    (hu.local (a.admitted q)) (hv.local (a.admitted q')) hch).mp
      (hm.mono (region_le ⟨n,a.coord q⟩ hi'))

theorem AlongAt.transport (hx : s.AlongAt h a b P x)
    (he : P.toGlobal = P'.toGlobal) (t : Source R A) (c : t.smooth.chart.atlas.Pure p) :
    t.AlongAt h a c P' x :=
  ⟨x,x,hx.representative he (a.mem x) (P'.center x) t c⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
