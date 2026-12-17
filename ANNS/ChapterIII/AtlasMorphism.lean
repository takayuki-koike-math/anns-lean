module

public import ANNS.ChapterIII.AtlasSheaf

/-! # ANNS III.2.2. The unique local morphism over a holomorphic map -/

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

open Functions

def morphism (h : A.Regular B F) : A.object ⟶ B.object :=
  Functions.morphism A.functions B.functions (TopCat.ofHom ⟨F,h.continuous⟩)
    (fun _ x hg ↦ Good.comp hg (h x))

theorem pullback (a : A.object ⟶ B.object) (W : Opens Y) (s : B.Ring W)
    (x : Functions.pre (Functions.base a) W) :
    (show A.Ring (Functions.pre (Functions.base a) W) from a.val.c.app (op W) s).val x =
      s.val ⟨Functions.base a x.val,x.property⟩ :=
  Functions.sharp_value a W s x

theorem preserves (a : A.object ⟶ B.object) {g : Y → ℂ}
    (hg : B.Good g (Functions.base a x)) : A.Good (g ∘ Functions.base a) x := by
  obtain ⟨W,hw,hopen,hx⟩ := mem_nhds_iff.mp hg.near
  let V : Opens Y := ⟨W,hopen⟩
  let s := ofGood B V g fun y hy ↦ hw hy
  let t : A.Ring (Functions.pre (Functions.base a) V) := a.val.c.app (op V) s
  exact section_good t (fun z ↦ pullback a V s z) hx

theorem regular_of_morphism (a : A.object ⟶ B.object) : A.Regular B (Functions.base a) := by
  intro x
  let y := Functions.base a x
  apply (regularAt_iff (B.admits_chart y) (B.mem y)).mpr
  refine ⟨(Functions.base a).hom.continuous.continuousAt,fun i ↦ ?_⟩
  exact preserves a ((good_pi.mp (good_chart (B.admits_chart y) (B.mem y))) i)

theorem unique (h : A.Regular B F) {a : A.object ⟶ B.object}
    (he : ∀ x, Functions.base a x = F x) : a = morphism h :=
  Functions.morphism_ext (TopCat.ext he)

def maps (A : Atlas X) (B : Atlas Y) :
    {F : X → Y // A.Regular B F} ≃ (A.object ⟶ B.object) where
  toFun f := morphism f.property
  invFun a := ⟨Functions.base a,regular_of_morphism a⟩
  left_inv _ := rfl
  right_inv _ := Functions.morphism_ext rfl

theorem comp_morphism (hf : A.Regular B F) (hg : B.Regular C G) :
    morphism (hg.comp hf) = morphism hf ≫ morphism hg :=
  Functions.morphism_ext rfl

theorem id_morphism (A : Atlas X) : morphism (identity A) = 𝟙 A.object :=
  Functions.morphism_ext rfl

end Atlas

end ANNS.ChapterIII.ComplexGeometry
