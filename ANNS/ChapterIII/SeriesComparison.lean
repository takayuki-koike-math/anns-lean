module

public import ANNS.ChapterIII.SeriesTransport
public import ANNS.ChapterIII.SeriesFinite
public import ANNS.ChapterIII.UnbufferedUniqueness

/-! # ANNS III.2.100. Agreement with the finite chart formulas, including all earlier smooth-model constructions. -/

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

theorem IsWeighted.unique_on (hs : IsWeighted h a C K q T₀ U Ω u S)
    (ht : IsWeighted h a C K q T₀ V Ω u S') (hu : Psh Ω u) : S = S' := by
  have hc : (Ω : Set (H n)) ⊆ (a.coord q).target := by
    obtain ⟨_,hQ,_⟩ := hs
    exact hQ.chart
  apply Restriction.current_ext
  intro B hb hi
  obtain ⟨D,L,hi',hs',⟨W⟩,G,hd⟩ := test_window (h := h) (a := a) (q := q) hc hu hb hi
  exact ⟨D,hi',hs',(hs.restrict hi' W).unique (ht.restrict hi' W) hd⟩

theorem IsWedge.unique_on (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : IsWedge h a C K q T₀ V Ω u S') (hu : Psh Ω u) : S = S' := by
  obtain ⟨_,hS,rfl⟩ := hs
  obtain ⟨_,hT,rfl⟩ := ht
  exact congrArg Frame.dd (hS.unique_on hT hu)

theorem of_finite_weighted (hs : Source.IsWeighted h a C K q T₀ U Ω u S) :
    IsWeighted h a C K q T₀ U Ω u S := by
  obtain ⟨P,hP,ha,rfl⟩ := hs
  refine ⟨P.series,⟨hP.sub,hP.chart,P.series_inside hP.inside,?_⟩,P.series_admissible ha,
    (P.series_weighted Ω (P.mass ha)).symm⟩
  intro η f he
  rw [P.series_functional Ω P.one,hP.value _ _ he]

theorem of_finite (hs : Source.IsWedge h a C K q T₀ U Ω u S) :
    IsWedge h a C K q T₀ U Ω u S := by
  obtain ⟨T,hT,rfl⟩ := hs
  exact ⟨T,of_finite_weighted hT,rfl⟩

theorem agree_finite (hs : IsWedge h a C K q T₀ U Ω u S)
    (ht : Source.IsWedge h a C K q T₀ V Ω u S') (hu : Psh Ω u) : S = S' :=
  hs.unique_on (of_finite ht) hu

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
