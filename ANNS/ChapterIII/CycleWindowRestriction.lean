module

public import ANNS.ChapterIII.TrimWeightedFamily

/-! # ANNS III.2.100. Compatibility of the intrinsic weighted current and wedge with smaller windows -/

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

variable {h a C K q T₀} {V D : Opens (H n)} {Q : Family p n}

theorem Extension.push {η : Field (Bidegree.Test D) n} {f : Test h a C K k}
    (he : Extension h a C K q η f) (hi : D ≤ Ω) :
    Extension h a C K q (Restriction.push hi η) f := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold Extension at *
  rw [form_push]
  exact he

theorem Realizes.trim (hQ : Realizes h a C K q T₀ U Ω Q)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    Realizes h a C K q T₀ V D (Q.trim W.compact.isClosed) := by
  refine ⟨W.inner.trans W.outer,W.inner.trans W.chart,
    Q.trim_inside W.compact.isClosed W.outer,fun η f he ↦ ?_⟩
  exact (Q.trim_integral hi W.compact.isClosed W.inner Q.one η).symm.trans
    (hQ.value _ _ (he.push hi))

theorem IsWeighted.restrict (hs : IsWeighted h a C K q T₀ U Ω u S)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    IsWeighted h a C K q T₀ V D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨Q,hQ,h₀,rfl⟩ := hs
  exact ⟨_,hQ.trim hi W,Q.trim_admissible W.compact.isClosed h₀,
    Q.trim_weighted hi W.compact.isClosed W.inner _⟩

theorem IsWedge.restrict (hs : IsWedge h a C K q T₀ U Ω u S)
    (hi : D ≤ Ω) (W : Window h a q D V) :
    IsWedge h a C K q T₀ V D u (PotentialCurrent.restrict hi S) := by
  obtain ⟨T,hT,rfl⟩ := hs
  exact ⟨_,hT.restrict hi W,restrict_dd hi T⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
