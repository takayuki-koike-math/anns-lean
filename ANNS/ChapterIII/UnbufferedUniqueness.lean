module

public import ANNS.ChapterIII.GluingSingularRestriction
public import ANNS.ChapterIII.WedgeRestriction

/-! # ANNS III.2.100. Uniqueness on arbitrary open chart domains without a global regularizing sequence -/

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

theorem test_window (ho : (Ω : Set (H n)) ⊆ (a.coord q).target)
    (hu : Psh Ω u) {B : Set (H n)} (hb : IsCompact B) (hi : B ⊆ Ω) :
    ∃ D V : Opens (H n),D ≤ Ω ∧ B ⊆ D ∧ Nonempty (Window h a q D V) ∧
      ∃ G,Descent V u G := by
  obtain ⟨V,hb',hv,G,hd⟩ := descent_near_compact hu hb hi
  obtain ⟨L,hl,hs,ht⟩ := exists_compact_between hb V.isOpen hb'
  exact ⟨⟨interior L,isOpen_interior⟩,V,(interior_subset.trans ht).trans hv,hs,
    ⟨L,hl,interior_subset,ht,(ht.trans hv).trans ho⟩,G,hd⟩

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

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
