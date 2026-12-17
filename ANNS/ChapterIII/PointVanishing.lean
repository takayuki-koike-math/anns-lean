module

public import ANNS.ChapterIII.ManifoldIdealStalk

/-! # ANNS III.2.18. The point ideal sheaf, its stalk and the locus off the point. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {U V W : Opens X} {S : Set X}

abbrev pointIdeal (A : Atlas X) (p : X) := A.ideal {p}

theorem pointIdeal_mem (hx : x ∈ U) (s : A.Ring U) :
    s ∈ (A.pointIdeal x).obj (op U) ↔ s.val ⟨x,hx⟩ = 0 := by
  rw [pointIdeal,mem_ideal]
  refine ⟨fun h ↦ h ⟨x,hx⟩ rfl,?_⟩
  rintro hs ⟨y,hy⟩ (he : y = x)
  subst y
  exact hs

theorem ideal_disjoint (h : Disjoint (U : Set X) S) : (A.ideal S).obj (op U) = ⊤ := by
  apply eq_top_iff.mpr
  intro s _
  exact fun y hy ↦ (Set.disjoint_left.mp h y.property hy).elim

theorem pointIdeal_off (hx : x ∉ U) : (A.pointIdeal x).obj (op U) = ⊤ :=
  ideal_disjoint (Set.disjoint_singleton_right.mpr hx)

theorem pointIdeal_stalk (A : Atlas X) (x : X) :
    A.idealStalk {x} x = IsLocalRing.maximalIdeal (LocalRing A.object x) := by
  ext z
  rw [mem_idealStalk]
  constructor
  · rintro ⟨U,hx,s,hs,rfl⟩
    exact (A.object.value_eq_zero (U := U) ⟨x,hx⟩ s).mp
      ((value s _).trans (hs ⟨x,hx⟩ rfl))
  · intro hz
    obtain ⟨U,hx,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq A.object.space.presheaf z
    exact ⟨U,hx,s,(pointIdeal_mem (A := A) hx s).mpr
      ((value (A := A) s _).symm.trans
        ((A.object.value_eq_zero (U := U) ⟨x,hx⟩ s).mpr hz)),rfl⟩

theorem idealStalk_off (A : Atlas X) (hs : IsClosed S) (hx : x ∉ S) :
    A.idealStalk S x = ⊤ := by
  rw [Ideal.eq_top_iff_one,mem_idealStalk]
  let U : Opens X := ⟨Sᶜ,hs.isOpen_compl⟩
  exact ⟨U,hx,1,fun y hy ↦ (y.property hy).elim,
    map_one (A.object.space.presheaf.germ U x hx).hom⟩

theorem pointIdeal_stalk_off [T1Space X] (A : Atlas X) {y : X} (h : x ≠ y) :
    A.idealStalk {y} x = ⊤ := A.idealStalk_off isClosed_singleton h


end Atlas

end ANNS.ChapterIII.ComplexGeometry
