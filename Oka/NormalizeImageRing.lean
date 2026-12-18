module

public import Oka.NormalizeFibreDescent

/-! The direct image ring and actual sections defined by weak functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

abbrev above (A : Functions X) (U : Opens X) := pre (projection A) U

/-- Ring rather than module direct image. -/
abbrev imageRing (A : Functions X) : TopCat.Sheaf RingCat.{0} (TopCat.of X) :=
  ((Opens.map (projection A)).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology (Branch A))).obj (functions A).R

abbrev imageVal (w : above A U) : Coeff (imageRing A) U →+* ℂ :=
  (functions A).ev w

/-- Restrict a section over the full preimage to the regular locus downstairs.
The values outside the regular locus are immaterial. -/
def descend (a : Atlas A) (s : Coeff (imageRing A) U) : X → ℂ :=
  sectionFn (functions A) (above A U) s ∘ lift a

theorem descend_weak (a : Atlas A) (s : Coeff (imageRing A) U) (h : p ∈ U) :
    Weak A p (descend a s) := by
  apply weak_of_fibre a
  intro w hw
  exact sectionFn_hol (A := functions A) (U := above A U) s (show w.base ∈ U by rwa [hw])

theorem descend_value (a : Atlas A) (s : Coeff (imageRing A) U) (w : above A U) :
    w.val.val (descend a s) = imageVal w s := by
  unfold descend
  refine (eval_descend a (w := w.val) ?_).trans (sectionFn_apply (A := functions A) (U := above A U) s w.property)
  intro z hz
  exact sectionFn_hol (A := functions A) (U := above A U) s (show z.base ∈ U by rw [hz]; exact w.property)

theorem realize_section (hf : ∀ x ∈ U, Weak A x f) :
    ∃ s : Coeff (imageRing A) U, ∀ w : above A U, imageVal w s = w.val.val f :=
  Normalize.glue (A := functions A) (U := above A U) (f := fun w => w.val f)
    (fun _ hw => hol_val (hf _ hw))
end Oka.Grauert.Normalize
