module

public import ANNS.ChapterIII.ClosedStructureSheaf
public import ANNS.ChapterIII.QuotientSections

/-! # ANNS III.2.28. The kernel of restriction is the given ideal on every open set -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

def restriction (U : Opens R.space) : Sections R.space U →+* J.ring (J.pre U) where
  toFun s := ⟨fun x ↦ J.proj x.val x.property s,J.local_class _ le_rfl s⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' s t := Subtype.ext (funext fun _ ↦ map_add _ s t)
  map_mul' s t := Subtype.ext (funext fun _ ↦ map_mul _ s t)

theorem restriction_apply (s : Sections R.space U) (x : J.pre U) :
    (J.restriction U s).val x = J.proj x.val x.property s := rfl

theorem kernel_iff (s : Sections R.space U) :
    J.restriction U s = 0 ↔ s ∈ J.onOpen U := by
  rw [J.onOpen_iff]
  constructor
  · intro e x
    by_cases hx : x.val ∈ J.support
    · let y : J.pre U := ⟨⟨x.val,hx⟩,x.property⟩
      exact (J.proj_eq_zero y.val y.property s).mp
        (congrArg (fun t : J.ring (J.pre U) ↦ t.val y) e)
    rw [J.off_support hx]
    exact Submodule.mem_top
  intro h
  exact Subtype.ext (funext fun x ↦
    (J.proj_eq_zero x.val x.property s).mpr (h ⟨x.val.val,x.property⟩))

abbrev direct : R.space.toTopCat.Sheaf CommRingCat.{0} :=
  (TopCat.Sheaf.pushforward CommRingCat J.j).obj J.sheaf

def restrictHom : R.space.presheaf ⟶ J.direct.obj where
  app U := CommRingCat.ofHom (J.restriction U.unop)
  naturality := by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (funext fun x ↦ J.proj_res i.unop x.val x.property s)

theorem kernel_eq (U : Opens R.space) :
    RingQuotient.ker J.restrictHom (op U) = J.onOpen U :=
  Ideal.ext fun s ↦ (RingHom.mem_ker.trans (J.kernel_iff s))

theorem pre_surjective (D : Opens J.base) : ∃ V : Opens R.space, J.pre V = D := by
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp D.isOpen
  exact ⟨⟨V,hV⟩,SetLike.coe_injective he⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
