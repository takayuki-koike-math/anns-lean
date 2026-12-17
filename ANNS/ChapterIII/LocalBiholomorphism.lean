module

public import ANNS.ChapterIII.VectorSpaceAtlas

/-! # ANNS III.2.15. Local biholomorphisms between open submanifolds. -/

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

def LocallyBiholomorphicAt (A : Atlas X) (B : Atlas Y) (F : X → Y) (x : X) : Prop :=
  ∃ (U : Opens X) (V : Opens Y), x ∈ U ∧ ∃ d : (A.openAtlas U).Biholo (B.openAtlas V),
    ∀ z : U, (d.e z).val = F z.val

theorem LocallyBiholomorphicAt.injective (h : A.LocallyBiholomorphicAt B F x) :
    ∃ U ∈ 𝓝 x, Set.InjOn F U := by
  obtain ⟨U,V,hx,d,he⟩ := h
  refine ⟨U,U.isOpen.mem_nhds hx,fun y hy z hz h' ↦ ?_⟩
  exact congrArg Subtype.val (d.e.injective (a₁ := (⟨y,hy⟩ : U)) (a₂ := (⟨z,hz⟩ : U))
    (Subtype.ext ((he ⟨y,hy⟩).trans (h'.trans (he ⟨z,hz⟩).symm))))

theorem Biholo.locally (d : A.Biholo B) (x : X) :
    A.LocallyBiholomorphicAt B d.e x := by
  let U : Opens X := ⊤
  let V : Opens Y := ⊤
  refine ⟨U,V,trivial,⟨{
    toFun z := ⟨d.e z.val,trivial⟩
    invFun z := ⟨d.e.symm z.val,trivial⟩
    left_inv z := Subtype.ext (d.e.symm_apply_apply z.val)
    right_inv z := Subtype.ext (d.e.apply_symm_apply z.val) },?_,?_⟩,fun _ ↦ rfl⟩
  · intro z
    exact (into_open (s := d.e ∘ Subtype.val) (fun _ ↦ rfl)).mpr
      ((d.hol _).comp ((open_embedding A U).immersion.regular z))
  · intro z
    exact (into_open (s := d.e.symm ∘ Subtype.val) (fun _ ↦ rfl)).mpr
      ((d.inv _).comp ((open_embedding B V).immersion.regular z))


end Atlas

end ANNS.ChapterIII.ComplexGeometry
