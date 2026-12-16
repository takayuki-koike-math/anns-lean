module

public import ANNS.ChapterII.LocalDRWeights

/-! # ANNS II.3.65. The smooth module laws on every open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Weights

variable (w : Weights E P)

theorem scale_const (U : Opens X) (f : (smooth E X).ring U) (z : ℂ)
    (e : ∀ x, f.val x = z) (s : P.obj U) : w.scale U f s = z • s := by
  have h := w.scale_local f s (le_refl U) (constant E X z) (fun x ↦ (e x).symm)
  rwa [P.restriction_refl,P.restriction_refl,w.const] at h

theorem scale_res (i : V ≤ U) (f : (smooth E X).ring U) (s : P.obj U) :
    P.restriction V U i (w.scale U f s) =
      w.scale V ((smooth E X).restrict (homOfLE i) f) (P.restriction V U i s) := by
  apply w.glues.ext
  intro x
  obtain ⟨D,hx,j,g,hg⟩ := realize_near ((smooth E X).restrict (homOfLE i) f) x
  refine ⟨D,hx,j,?_⟩
  rw [w.scale_local _ _ j g hg,P.restriction_comp,P.restriction_comp]
  exact w.scale_local _ _ _ g hg

theorem scale_add (U : Opens X) (f : (smooth E X).ring U) (s t : P.obj U) :
    w.scale U f (s+t) = w.scale U f s + w.scale U f t := by
  apply w.glues.ext
  intro x
  obtain ⟨V,hx,i,g,hg⟩ := realize_near f x
  refine ⟨V,hx,i,?_⟩
  rw [map_add,w.scale_local _ _ i g hg,w.scale_local _ _ i g hg,
    w.scale_local _ _ i g hg,map_add,map_add]

theorem add_scale (U : Opens X) (f g : (smooth E X).ring U) (s : P.obj U) :
    w.scale U (f+g) s = w.scale U f s + w.scale U g s := by
  apply w.glues.ext
  intro x
  obtain ⟨V,hx,i,a,ha⟩ := realize_near f x
  obtain ⟨W,hy,j,b,hb⟩ := realize_near g x
  let k : V ⊓ W ≤ U := inf_le_left.trans i
  have ha' : Realizes f a k := fun y ↦ ha ⟨y.val,y.property.1⟩
  have hb' : Realizes g b k := fun y ↦ hb ⟨y.val,y.property.2⟩
  have e : Realizes (f+g) (a+b) k := fun y ↦ congrArg₂ (· + ·) (ha' y) (hb' y)
  refine ⟨V ⊓ W,⟨hx,hy⟩,k,?_⟩
  rw [map_add,w.scale_local _ _ k _ e,w.scale_local _ _ k _ ha',w.scale_local _ _ k _ hb',w.add]

theorem mul_scale (U : Opens X) (f g : (smooth E X).ring U) (s : P.obj U) :
    w.scale U (f*g) s = w.scale U f (w.scale U g s) := by
  apply w.glues.ext
  intro x
  obtain ⟨V,hx,i,a,ha⟩ := realize_near f x
  obtain ⟨W,hy,j,b,hb⟩ := realize_near g x
  let k : V ⊓ W ≤ U := inf_le_left.trans i
  have ha' : Realizes f a k := fun y ↦ ha ⟨y.val,y.property.1⟩
  have hb' : Realizes g b k := fun y ↦ hb ⟨y.val,y.property.2⟩
  have e : Realizes (f*g) (a*b) k := fun y ↦ congrArg₂ (· * ·) (ha' y) (hb' y)
  refine ⟨V ⊓ W,⟨hx,hy⟩,k,?_⟩
  rw [w.scale_local _ _ k _ e,w.scale_local _ _ k _ ha',w.scale_local _ _ k _ hb',w.mul]

abbrev smoothModule (U : Opens X) : Module ((smooth E X).ring U) (P.obj U) where
  smul := w.scale U
  one_smul s := (w.scale_const U 1 1 (fun _ ↦ rfl) s).trans (one_smul ℂ _)
  mul_smul := w.mul_scale U
  smul_zero f := by
    have h := w.scale_add U f 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  smul_add := w.scale_add U
  add_smul := w.add_scale U
  zero_smul s := (w.scale_const U 0 0 (fun _ ↦ rfl) s).trans (zero_smul ℂ _)

end Weights

end ANNS.ChapterII.LocalDeRham
