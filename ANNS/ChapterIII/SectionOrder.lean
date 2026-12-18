module

public import ANNS.ChapterIII.FamilyZeroSet

/-! # ANNS III.2.62. Finiteness for a nonzero section over a connected manifold -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open Components

theorem zero_on (h : IsComplexManifold R) {C : Set R.space} (hc : IsPreconnected C)
    (hx : x ∈ C) (hz : F.germ x = 0) : ∀ y ∈ C, F.germ y = 0 := by
  have hr : C ⊆ regularSet R := by rw [manifold_regular h];exact subset_univ _
  have he := propagate (example_2_31_i h) hr hc (analytic_zeros F) hx ((interior_zeros h).mpr hz)
  exact fun y hy ↦ (interior_zeros h).mp (he hy)

theorem ofSection_ne (h : IsComplexManifold R) [PreconnectedSpace R.space]
    {f : Sections R.space ⊤} (hf : f ≠ 0) (y : R.space) :
    (Family.ofSection R f).germ y ≠ 0 := by
  intro hz
  apply hf
  apply TopCat.Presheaf.section_ext R.space.sheaf ⊤
  intro z hz'
  rw [map_zero]
  exact zero_on h isPreconnected_univ (mem_univ _) hz z (mem_univ z)

def ord (R : LocRingSpC) (A : Set R.space) (f : Sections R.space ⊤) : ℕ∞ :=
  exponent A (Family.ofSection R f)

theorem ord_zero (ha : Hypersurface R A) : ord R A 0 = ⊤ :=
  (exponent_eq_top ha).mpr fun x _ ↦ map_zero (germAt R (U := ⊤) (x := x) trivial)

theorem ord_top (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    [PreconnectedSpace R.space] {f : Sections R.space ⊤} :
    ord R A f = ⊤ ↔ f = 0 := by
  refine ⟨fun hz ↦ ?_,fun hf ↦ hf ▸ ord_zero ha⟩
  obtain ⟨y,hy⟩ := hi.1
  by_contra hf
  exact ofSection_ne ha.1 hf y ((exponent_eq_top ha).mp hz y hy)

theorem ord_mul (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (f g : Sections R.space ⊤) : ord R A (f*g) = ord R A f + ord R A g := by
  unfold ord
  rw [← exponent_mul ha hi]
  exact iInf_congr fun y ↦ iInf_congr fun _ ↦ congrArg _
    (map_mul (germAt R (x := y) (U := ⊤) trivial) f g)

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
