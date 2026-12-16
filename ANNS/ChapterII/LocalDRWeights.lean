module

public import ANNS.ChapterII.LocalDRScalars

/-! # ANNS II.3.65. Smooth multiplication from local agreement of global actions. -/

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

/-- Data available before passing to a smooth function defined only on the open set.
The weights by global functions commute with restriction and depend only on local values. -/
structure Weights (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (P : LinearOpenPresheaf.{0,0} X) where
  glues : Glues P
  act : ∀ U : Opens X, (smooth E X).ring ⊤ → P.obj U →ₗ[ℂ] P.obj U
  congr : ∀ (U : Opens X) (a b : (smooth E X).ring ⊤), Set.EqOn (glob a) (glob b) U →
    ∀ s, act U a s = act U b s
  add : ∀ U a b s, act U (a+b) s = act U a s + act U b s
  mul : ∀ U a b s, act U (a*b) s = act U a (act U b s)
  const : ∀ U z s, act U (constant E X z) s = z • s
  natural : ∀ {V U} (i : V ≤ U) f s,
    P.restriction V U i (act U f s) = act V f (P.restriction V U i s)

namespace Weights

variable (w : Weights E P)

def Product (f : (smooth E X).ring U) (s t : P.obj U) : Prop :=
  ∀ ⦃V : Opens X⦄ (i : V ≤ U) (g : (smooth E X).ring ⊤), Realizes f g i →
    P.restriction V U i t = w.act V g (P.restriction V U i s)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

theorem product_exists (f : (smooth E X).ring U) (s : P.obj U) :
    ∃ t, w.Product f s t := by
  choose D hx i g hg using realize_near f
  have ht (a b : U) :
      P.restriction (D a ⊓ D b) _ inf_le_left (w.act (D a) (g a) (P.restriction _ _ (i a) s)) =
      P.restriction (D a ⊓ D b) _ inf_le_right (w.act (D b) (g b) (P.restriction _ _ (i b) s)) := by
    rw [w.natural,w.natural,P.restriction_comp,P.restriction_comp]
    exact w.congr (D a ⊓ D b) (g a) (g b) (fun x h ↦
      (hg a ⟨x,h.1⟩).trans (hg b ⟨x,h.2⟩).symm) _
  obtain ⟨t,ht⟩ := w.glues.glue D i
    (fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
    (fun a ↦ w.act (D a) (g a) (P.restriction _ _ (i a) s)) ht
  refine ⟨t,?_⟩
  intro V j k hk
  apply w.glues.ext
  intro x
  let a : U := ⟨x.val,j x.property⟩
  refine ⟨V ⊓ D a,⟨x.property,hx a⟩,inf_le_left,?_⟩
  rw [w.natural,P.restriction_comp,P.restriction_comp,
    ← P.restriction_comp _ (D a) U inf_le_right (i a) t,ht,w.natural,P.restriction_comp]
  exact w.congr (V ⊓ D a) (g a) k (fun y h ↦
    (hg a ⟨y,h.2⟩).trans (hk ⟨y,h.1⟩).symm) _

def scale (U : Opens X) (f : (smooth E X).ring U) (s : P.obj U) :=
  (w.product_exists f s).choose

theorem scale_local (f : (smooth E X).ring U) (s : P.obj U)
    (i : V ≤ U) (g : (smooth E X).ring ⊤) (h : Realizes f g i) :
    P.restriction V U i (w.scale U f s) = w.act V g (P.restriction V U i s) :=
  (w.product_exists f s).choose_spec i g h

end Weights

end ANNS.ChapterII.LocalDeRham
