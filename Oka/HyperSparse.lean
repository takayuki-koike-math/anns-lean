module

public import Oka.HyperDegenerate

/-! Page degeneration from separated positions, finite width or height, or non-adjacent total degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 111000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (E : E₂CohomologicalSpectralSequence D)
variable {s l u : ℤ}

theorem sparse (t : ∀ p q r : ℤ, 2 ≤ r → s ≤ r →
      IsZero ((E.page 2).X (p,q)) ∨ IsZero ((E.page 2).X (p+r,q+1-r))) :
    Degenerates E s := by
  intro p q r hr e
  constructor
  · have b := t (p-r) (q+r-1) r hr e
    rw [sub_add_cancel,show q+r-1+1-r = q by omega] at b
    rcases b with a | a
    · exact (pages_zero E _ a r hr).eq_of_src _ _
    · exact (pages_zero E _ a r hr).eq_of_tgt _ _
  · rcases t p q r hr e with a | a
    · exact (pages_zero E _ a r hr).eq_of_src _ _
    · exact (pages_zero E _ a r hr).eq_of_tgt _ _

theorem columns (h : u-l < s)
    (t : ∀ i j : ℤ, i < l ∨ u < i → IsZero ((E.page 2).X (i,j))) :
    Degenerates E s := by
  apply sparse
  intro p q r _ _
  by_cases e : p < l
  · exact Or.inl (t p q (Or.inl e))
  · exact Or.inr (t _ _ (Or.inr (by omega)))

theorem rows (h : u-l+1 < s)
    (t : ∀ i j : ℤ, j < l ∨ u < j → IsZero ((E.page 2).X (i,j))) :
    Degenerates E s := by
  apply sparse
  intro p q r _ _
  by_cases e : u < q
  · exact Or.inl (t p q (Or.inr e))
  · exact Or.inr (t _ _ (Or.inl (by omega)))

theorem parity (v : ℤ) (t : ∀ i j : ℤ, (i+j)%2 ≠ v → IsZero ((E.page 2).X (i,j))) :
    Degenerates E 2 := by
  apply sparse
  intro p q r _ _
  by_cases e : (p+q)%2 = v
  · exact Or.inr (t _ _ (by omega))
  · exact Or.inl (t _ _ e)
end Oka.Grauert.Hyper.Pages
