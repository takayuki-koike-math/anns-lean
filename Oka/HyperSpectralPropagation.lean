module

public import Oka.HyperSpectralConvergence
public import Oka.HyperFromTerms

/-! Vanishing at an individual position and stability of all terms propagate from the second page. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} (E : E₂CohomologicalSpectralSequence D)

theorem pages_zero (x : ℤ × ℤ) (h : IsZero ((E.page 2).X x)) (r : ℤ) (hr : 2 ≤ r) :
    IsZero ((E.page r hr).X x) := by
  induction r using Int.inductionOn' (b := 2) with
  | zero => exact h
  | succ r l ih =>
    have e : (E.page r l).ExactAt x :=
      (exactAt_iff _ _).mpr (ShortComplex.exact_of_isZero_X₂ _ (ih l))
    exact e.isZero_homology.of_iso (E.iso r (r+1) x rfl l).symm
  | pred r l _ => omega

theorem Stable.pages (s : Stable P) (t : ∀ x, P ((E.page 2).X x))
    (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) : P ((E.page r hr).X x) := by
  induction r using Int.inductionOn' (b := 2) generalizing x with
  | zero => exact t x
  | succ r l ih =>
    exact s.of_iso (E.iso r (r+1) x rfl l).symm (s.homology (E.page r l) (ih l) x)
  | pred r l _ => omega

variable {E} {a n : ℤ} {A : D} (c : Convergence E a n A)

theorem Stable.grades (s : Stable P) (t : ∀ x, P ((E.page 2).X x)) (q : ℤ) : P (c.gr q) :=
  let r := max 2 (max (q-a+2) (n-q+1))
  s.of_iso (c.stable r q (by omega) (by omega) (by omega)).symm (s.pages E t _ _ _)

theorem Stable.stages (s : Stable P) (t : ∀ x, P ((E.page 2).X x)) (q : ℤ) : P (c.obj q) := by
  induction q using Int.inductionOn' (b := a) with
  | zero => exact s.zero (c.zero a le_rfl)
  | succ q _ ih =>
    exact s.extension _ (c.exact q) ih (s.grades c t q)
  | pred q l _ => exact s.zero (c.zero _ (by omega))
end Oka.Grauert.Hyper
