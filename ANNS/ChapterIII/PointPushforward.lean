module

public import ANNS.ChapterIII.BlowupMultiplicity

/-! # ANNS III.2.70. Reading the strict and total transform over a point of local dimension at least two. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

open PointBlowup Principal LocalEquation Fractions

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)

theorem dimension_of_point_prime (P : Weil.Component R) (ha : P.val ⊆ {x}) :
    h.chart.dimension x = 1 := by
  obtain ⟨y,hy⟩ := Weil.Component.nonempty P
  obtain rfl : y = x := ha hy
  have he : P.val = {y} := Set.Subset.antisymm ha (singleton_subset_iff.mpr hy)
  have hc := P.property.2.2 y hy
  rw [he,Codimension.atPoint_eq (Dimension.local_modeled h.chart y) (point_dimension R y)] at hc
  omega

theorem point_small (hx : 1 < h.chart.dimension x) : Small R {x} :=
  fun P ha ↦ (ne_of_gt hx) (dimension_of_point_prime h P ha)

theorem point_push (hn : 1 ≤ n) (D : Weil.Divisor R) :
    let f := blowdown_over h hp
    let s := point_small h (x := x) (by omega)
    pushforward h (upstairs h hp) f s ⟨pointTotal h hp D,total_mem _ _ _ _ D⟩ = D :=
  push_total _ _ _ _ D

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
