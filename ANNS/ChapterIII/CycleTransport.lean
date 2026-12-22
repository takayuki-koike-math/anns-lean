module

public import ANNS.ChapterIII.FrameChartExtension
public import ANNS.ChapterIII.ScalarPullNaturality

/-! # ANNS III.2.100. Realizations of the cycle in overlapping charts act on the same manifold tests -/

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

abbrev toChart (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q q' : R.space) :=
  (a.coord q') ∘ (a.coord q).symm

structure Overlap (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q q' : R.space)
    (Ω D : Opens (H n)) : Prop where
  domain : (Ω : Set (H n)) ⊆ ((a.coord q).symm.trans (a.coord q')).source
  into : (D : Set (H n)) ⊆ ((a.coord q').symm.trans (a.coord q)).source
  transition : Biholomorphic (toChart h a q q') (toChart h a q' q) Ω D

theorem Extension.transport (H : Overlap h a q q' Ω D)
    {η : Field (Bidegree.Test Ω) n} {f : Test h a C K k}
    (he : Extension h a C K q η f) :
    Extension h a C K q' (pullTest H.transition.symm η) f := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold Extension at *
  exact Eq.trans he (Frame.extend_change (a.coord q') (a.coord q)
    (a.orientedCover.smooth q') (a.orientedCover.smooth q)
    H.transition.symm H.into H.domain η).symm

theorem Realizes.transport (hQ : Realizes h a C K q T₀ U Ω Q)
    (hQ' : Realizes h a C K q' T₀ V D Q') (H : Overlap h a q q' Ω D)
    (η : Field (Bidegree.Test D) n) :
    Q.functional Ω Q.one (pullTest H.transition η) = Q'.functional D Q'.one η := by
  obtain ⟨f,hf⟩ := extension (r := p*2) h a C K q hQ.chart (pullTest H.transition η)
  have hg := hf.transport H
  rw [show pullTest H.transition.symm (pullTest H.transition η) = η from pullTest_cancel H.transition.symm η] at hg
  exact (hQ.value _ _ hf).trans (hQ'.value _ _ hg).symm

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
