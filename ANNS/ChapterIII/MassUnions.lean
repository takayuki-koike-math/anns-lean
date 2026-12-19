module

public import ANNS.ChapterIII.TransferRegularMass

/-! # ANNS III.2.100. Finite local comparison of the regular volume across compact boxes -/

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

variable {s h a b q x}

omit [Nonempty (regularPart R A)] in
theorem goodMass.union {ι : Type} [Finite ι] {Z : ι → Set (Model p)}
    {D : Set (Model p)}
    (hz : ∀ i,MeasurableSet (Z i)) (he : D =ᵐ[MeasureTheory.volume] ⋃ i,Z i)
    (ht : ∀ i,s.goodMass h a b q x u (Z i)) :
    s.goodMass h a b q x u D := by
  unfold goodMass IntegrableOn
  rw [Measure.restrict_congr_set he]
  refine ⟨?_,integrableOn_finite_iUnion.mpr fun i ↦ (ht i).2⟩
  apply (ae_restrict_iff' (MeasurableSet.iUnion hz)).mpr
  have hh := ae_all_iff.mpr fun i ↦ (ae_restrict_iff' (hz i)).mp (ht i).1
  filter_upwards [hh] with w hw
  intro he'
  obtain ⟨i,hi⟩ := mem_iUnion.mp he'
  exact hw i hi

omit [Nonempty (regularPart R A)] in
theorem mass_iff : s.IntegrableAlong h a b q U u ↔ ∀ (x : s.domain.space) (D : Set (Model p)),
    IsCompact D → D ⊆ s.patch h a b q x → MapsTo (s.view h a b x q) D U →
      s.goodMass h a b q x u D := by
  unfold IntegrableAlong
  refine forall_congr' fun x ↦ forall_congr' fun D ↦ forall_congr' fun _ ↦
    forall_congr' fun hs ↦ forall_congr' fun _ ↦ ?_
  dsimp only [IntegrableOn]
  rw [s.regular_box h a b q x hs]
  rfl

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
