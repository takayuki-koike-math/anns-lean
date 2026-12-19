module

public import ANNS.ChapterIII.DivisorCurrentAdd

/-! # ANNS III.2.98. Support on the union of prime divisors with nonzero coefficient and preservation of type -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

theorem support_total : supportedOn h a C K (Weil.support D) k (F.total D) := by
  intro f hf
  rw [F.finite_sum D f (carrier h a C K f).isCompact (Subset.refl _)]
  apply Finset.sum_eq_zero
  intro P hP
  have hn := ((on_compact D (carrier h a C K f).isCompact).mem_toFinset.mp hP).1
  exact mul_eq_zero_of_right _ (F.support P f (fun x hx ↦ hf x ⟨P,hn,hx⟩))

theorem compact_total (hc : IsCompact (Weil.support D)) :
    compactSupport h a C K k (F.total D) :=
  ⟨⟨_,hc⟩,F.support_total D⟩

theorem total_type {i j : ℕ} (hdeg : k + i + j = n * 2)
    (he : ∀ P,PureCurrent h a C K i j k (F.term P)) :
    PureCurrent h a C K i j k (F.total D) := by
  refine ⟨hdeg,?_⟩
  intro r t hd hn f hf
  rw [F.finite_sum D f (carrier h a C K f).isCompact (Subset.refl _)]
  refine Finset.sum_eq_zero (fun P _ ↦ ?_)
  rw [(he P).2 r t hd hn f hf,mul_zero]

theorem total_zero : F.total (0 : Divisor R) = 0 := map_zero F.hom

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
