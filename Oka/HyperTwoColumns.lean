module

public import Oka.HyperShortRow

/-! A short exact sequence for two neighbouring columns, and a unique-term comparison on an isolated diagonal. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ} {A : D}
variable (c : Convergence E a n A)

def unique (q : ℤ) (s : StopsAt E 2 (n-q) q)
    (h : ∀ i, i ≠ q → IsZero ((E.page 2).X (n-i,i))) :
    A ≅ (E.page 2).X (n-q,q) :=
  let _ := late c (q+1) (fun i e => h i (by omega))
  (asIso (c.emb (q+1))).symm ≪≫ rowIso c q (fun i e => h i (by omega)) ≪≫
    (graded q c le_rfl s).symm

def twoColumns (t : ∀ p q : ℤ, p < 0 ∨ 1 < p → IsZero ((E.page 2).X (p,q))) :
    ShortRow ((E.page 2).X (1,n-1)) A ((E.page 2).X (0,n)) := by
  have h := columns E (s := 2) (l := 0) (u := 1) (by omega) t
  have i : c.obj n ≅ c.gr (n-1) := by
    have e := rowIso c (n-1) (fun j b => t _ _ (Or.inr (by omega)))
    rw [sub_add_cancel] at e
    exact e
  have u := graded₂ (n-1) c h
  have v := graded₂ n c h
  rw [sub_sub_cancel] at u
  rw [sub_self] at v
  exact (ShortRow.ofExact _ (c.exact n)).transport
    (i ≪≫ u.symm) c.terminal v.symm
end Oka.Grauert.Hyper.Pages
