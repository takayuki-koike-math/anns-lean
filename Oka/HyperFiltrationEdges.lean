module

public import Oka.HyperSparse

/-! Tests for a filtration stage to be zero or exhaustive using only the second page on the relevant part of the diagonal. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ} {A : D}
variable (c : Convergence E a n A)

theorem zero_gr (q : ℤ) (h : IsZero ((E.page 2).X (n-q,q))) :
    IsZero (c.gr q) := by
  let r := max 2 (max (q-a+2) (n-q+1))
  exact (pages_zero E _ h r (by omega)).of_iso
    (c.stable r q (by omega) (by omega) (by omega)).symm

theorem next_iso (q : ℤ) (h : IsZero ((E.page 2).X (n-q,q))) :
    IsIso (c.next q) :=
  (c.exact q).isIso_f_iff.mpr (zero_gr c q h)

theorem early (q : ℤ) (h : ∀ i, i < q → IsZero ((E.page 2).X (n-i,i))) :
    IsZero (c.obj q) := by
  induction q using Int.inductionOn' (b := a) with
  | zero => exact c.zero _ le_rfl
  | succ i _ ih =>
    let _ := next_iso c i (h i (by omega))
    exact (ih (fun j e => h j (by omega))).of_iso (asIso (c.next i)).symm
  | pred i b _ => exact c.zero _ (by omega)

theorem late (q : ℤ) (h : ∀ i, q ≤ i → IsZero ((E.page 2).X (n-i,i))) :
    IsIso (c.emb q) := by
  induction q using Int.inductionOn' (b := n+1) with
  | zero => exact c.full _ (by omega)
  | succ i b _ => exact c.full _ (by omega)
  | pred i _ ih =>
    let _ := next_iso c (i-1) (h (i-1) le_rfl)
    have w : IsIso (c.emb (i-1+1)) := by
      rw [sub_add_cancel]
      exact ih (fun j e => h j (by omega))
    rw [← c.fac (i-1)]
    infer_instance

def rowIso (q : ℤ) (h : ∀ i, i < q → IsZero ((E.page 2).X (n-i,i))) :
    c.obj (q+1) ≅ c.gr q :=
  let _ : IsIso (c.out q) := (c.exact q).isIso_g_iff.mpr (early c q h)
  asIso (c.out q)
end Oka.Grauert.Hyper.Pages
