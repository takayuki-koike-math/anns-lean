module

public import ANNS.ChapterIII.SliceExtension

/-! # ANNS Mini-Exercise III.2.8(ii). Restriction of sections is locally surjective -/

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

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

variable {U V : Opens X} {x : X}

theorem germ_lift (s : h.atlas.Ring (pre S U)) (hx : x ∈ U) :
    ∃ g : X → ℂ, A.Good g x ∧ ∀ᶠ y in 𝓝 x, ∀ p : S, p.val = y → g p.val = extend s p := by
  by_cases hxS : x ∈ S
  · let v : S := ⟨x,hxS⟩
    obtain ⟨g,hg,he⟩ := (h.extension_iff (p := v)).mp (extend_good s hx)
    rw [EventuallyEq,Topology.IsInducing.subtypeVal.nhds_eq_comap,eventually_comap] at he
    exact ⟨g,hg,he⟩
  · refine ⟨fun _ ↦ 0,analyticAt_const,?_⟩
    filter_upwards [h.closed.isOpen_compl.eventually_mem hxS] with y hy p hp
    exact (hy (hp ▸ p.property)).elim

theorem section_lift (s : h.atlas.Ring (pre S U)) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧ ∃ t : A.Ring V, ∀ p : pre S V,
      (h.restriction V t).val p = s.val ⟨p.val,i p.property⟩ := by
  obtain ⟨g,hg,he⟩ := h.germ_lift s hx
  obtain ⟨D,hd,ho,hxD⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hx).and (hg.near.and he))
  let V : Opens X := ⟨D,ho⟩
  let i : V ≤ U := fun _ hy ↦ (hd hy).1
  let t := A.ofGood V g fun _ hy ↦ (hd hy).2.1
  refine ⟨V,i,hxD,t,fun p ↦ ?_⟩
  exact (h.restriction_apply t p).trans (((hd p.property).2.2 p.val rfl).trans
    (extend_eq s ⟨p.val,i p.property⟩))

abbrev direct :
    (TopCat.of X).Sheaf CommRingCat.{0} :=
  (TopCat.Sheaf.pushforward CommRingCat (j (S := S))).obj h.atlas.object.space.sheaf

abbrev restrictHom : A.object.space.presheaf ⟶ h.direct.obj :=
  h.inclusionMap.val.c

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
