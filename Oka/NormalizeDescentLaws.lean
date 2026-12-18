module

public import Oka.NormalizeImageRing

/-! Extensionality and restriction for the ring direct image. -/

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

theorem image_ext {s t : Coeff (imageRing A) U}
    (e : ∀ w : above A U, imageVal w s = imageVal w t) : s = t :=
  (functions A).ext (U := above A U) e

theorem descend_at (a : Atlas A) (s : Coeff (imageRing A) U)
    (w : above A U) (h : w.val.base ∈ reg A) :
    descend a s w.val.base = imageVal w s :=
  (w.val.eval_hol ((descend_weak a s (p := w.val.base) w.property).hol h)).symm.trans
    (descend_value a s w)

theorem descend_ext (a : Atlas A) {s t : Coeff (imageRing A) U}
    (e : ∀ x ∈ U, x ∈ reg A → descend a s x = descend a t x) : s = t := by
  apply image_ext
  intro w
  have hw : w.val.base ∈ U := w.property
  rw [← descend_value a,← descend_value a]
  apply w.val.eval_congr (descend_weak a s hw)
  exact eventually_nhdsWithin_iff.mpr ((U.isOpen.eventually_mem hw).mono e)

theorem lift_mem (a : Atlas A) (hx : x ∈ U) : lift a x ∈ above A U := by
  change (lift a x).base ∈ U
  rwa [base_lift]

theorem descend_apply (a : Atlas A) (s : Coeff (imageRing A) U) (hx : x ∈ U) :
    descend a s x = imageVal (U := U) ⟨lift a x,lift_mem a hx⟩ s :=
  sectionFn_apply (A := functions A) (U := above A U) s (lift_mem a hx)

theorem descend_res (a : Atlas A) (s : Coeff (imageRing A) U) (i : D ≤ U) (hx : x ∈ D) :
    descend a (ρ (imageRing A) i s) x = descend a s x := by
  rw [descend_apply a _ hx,descend_apply a _ (i hx)]
  exact (functions A).res (pre_le (projection A) i) ⟨lift a x,lift_mem a hx⟩ s
end Oka.Grauert.Normalize
