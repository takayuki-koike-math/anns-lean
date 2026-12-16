module

public import ANNS.ChapterII.RingedReconstructAtlas
public import ANNS.ChapterII.RingedReconstructGluing

/-! # II.3.97. Identification of sections on every open set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Reconstruction
variable (a : ∀ p : X.space, Patch X E p)

variable [FiniteDimensional ℝ E]

abbrev model : Functions X.space.toTopCat :=
  letI := charts a
  Functions.smooth 𝓘(ℝ,E) X.space.toTopCat

theorem represents_iff {W : Opens X.space} {g : X.space → ℂ} :
    Represents (X := X) W g ↔ Represents (X := (model a).object) W g := by
  let := charts a
  rw [represents_smooth (E := E) (Z := X.space.toTopCat)]
  refine ⟨fun h ↦ smooth_of_section a h,?_⟩
  intro h
  apply descend a
  intro p
  apply represents_image (a p).i
  apply (represents_smooth (E := E) (Z := TopCat.of (a p).V)).mpr
  intro x
  exact (h ⟨(a p).i.val.base x.val,x.property⟩).comp x.val (smooth_patch a p x.val)

theorem realizes {W : Opens X.space} (s : Sections X.space W) :
    ∃ t : (model a).ring W, ∀ x : W, t.val x = X.value x s := by
  classical
  let g := fun x : X.space ↦ if h : x ∈ W then X.value (U := W) ⟨x,h⟩ s else 0
  have hg (x : W) : X.value x s = g x.val := by simp [g,x.property]
  obtain ⟨t,ht⟩ := (represents_iff a (W := W) (g := g)).mp ⟨s,hg⟩
  exact ⟨t,fun x ↦ ((model a).value_point x t).symm.trans ((ht x).trans (hg x).symm)⟩

def asFunction (W : Opens X.space) : Sections X.space W →+* (model a).ring W where
  toFun s := (realizes a s).choose
  map_one' := Subtype.ext (funext fun x ↦ ((realizes a _).choose_spec x).trans (map_one _))
  map_zero' := Subtype.ext (funext fun x ↦ ((realizes a _).choose_spec x).trans (map_zero _))
  map_mul' s t := by
    apply Subtype.ext
    funext x
    exact ((realizes a _).choose_spec x).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((realizes a s).choose_spec x).symm ((realizes a t).choose_spec x).symm))
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact ((realizes a _).choose_spec x).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) ((realizes a s).choose_spec x).symm ((realizes a t).choose_spec x).symm))

theorem asFunction_apply (W : Opens X.space) (s : Sections X.space W) (x : W) :
    (asFunction a W s).val x = X.value x s := (realizes a s).choose_spec x

theorem asFunction_bijective (W : Opens X.space) : Function.Bijective (asFunction a W) := by
  constructor
  · intro s t h
    apply section_ext a
    intro x
    rw [← asFunction_apply a,← asFunction_apply a,h]
  · intro t
    classical
    let g := fun x : X.space ↦ if h : x ∈ W then t.val ⟨x,h⟩ else 0
    have hg (x : W) : g x.val = t.val x := by simp [g,x.property]
    obtain ⟨s,hs⟩ := (represents_iff a (W := W) (g := g)).mpr
      ⟨t,fun x ↦ ((model a).value_point x t).trans (hg x).symm⟩
    exact ⟨s,Subtype.ext <| funext fun x ↦
      (asFunction_apply a W s x).trans ((hs x).trans (hg x))⟩

end Reconstruction

end LocRingSpC
end ANNS.ChapterII.Ringed
