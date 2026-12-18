module

public import ANNS.ChapterIII.ClosedObject

/-! # ANNS III.2.34. Lifting any finite tuple of sections on one common neighbourhood -/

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

theorem common_lift {ι : Type} [Finite ι] (s : ι → J.ring (J.pre U)) (hx : x ∈ U) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧ ∃ a : ι → Sections R.space V, ∀ k,
      J.restriction V (a k) =
        J.restrict (homOfLE (show J.pre V ≤ J.pre U from fun _ h ↦ i h)) (s k) := by
  choose D _ hd t ht using fun k ↦ J.section_lift (s k) hx
  have ev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ k, y ∈ D k :=
    (U.isOpen.eventually_mem hx).and (eventually_all.mpr fun k ↦ (D k).isOpen.eventually_mem (hd k))
  obtain ⟨W,h,hW,hxW⟩ := mem_nhds_iff.mp ev
  let V : Opens R.space := ⟨W,hW⟩
  have j (k) : V ≤ D k := fun _ hy ↦ (h hy).2 k
  refine ⟨V,fun _ hy ↦ (h hy).1,hxW,fun k ↦
    R.space.presheaf.map (homOfLE (j k)).op (t k),fun k ↦ ?_⟩
  exact Subtype.ext (funext fun p ↦ (J.proj_res _ p.val p.property (t k)).trans
    (ht k ⟨p.val,j k p.property⟩))

theorem lift_global {ι : Type} [Finite ι] (s : ι → Sections J.object.space ⊤) (p : J.base) :
    ∃ V : Opens R.space, p.val ∈ V ∧ ∃ a : ι → Sections R.space V, ∀ k,
      J.restriction V (a k) = J.restrict (homOfLE le_top) (s k) := by
  obtain ⟨V,_,hx,a,h⟩ := J.common_lift (U := ⊤) (x := p.val) s trivial
  exact ⟨V,hx,a,h⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
