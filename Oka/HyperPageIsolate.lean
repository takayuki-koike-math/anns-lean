module

public import Oka.HyperPageLocus

/-! Vanishing or an actual isomorphism with a unique surviving entry, when read from a support bound. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ} {A : D}
variable (c : Convergence E a n A)
variable {H : ℤ → ℤ → Prop}

variable (u : Confined E H)

include c u in
theorem confined_zero (h : ∀ i, ¬ H (n-i) i) : IsZero A :=
  (early c (n+1) (fun i _ => u _ _ (h i))).of_iso c.terminal.symm

def sole (q : ℤ) (g : SingleAt H n q) : A ≅ c.gr q := by
  have t : IsIso (c.emb (q+1)) :=
    late c (q+1) (fun i l => u _ _ fun h => (show i ≠ q by omega) (g i h))
  exact (asIso (c.emb (q+1))).symm ≪≫
    rowIso c q (fun i l => u _ _ fun h => l.ne (g i h))

def survivor (q : ℤ) (h : IsolatedAt H n) (g : SingleAt H n q) :
    A ≅ (E.page 2).X (n-q,q) :=
  sole c u q g ≪≫ (graded q c le_rfl (u.stops h q)).symm

def soleStable (q : ℤ) (r : ℤ) (hr : 2 ≤ r) (l : q-r+2 ≤ a) (v : n-q < r)
    (g : SingleAt H n q) : A ≅ (E.page r hr).X (n-q,q) :=
  sole c u q g ≪≫ (c.stable r q hr l v).symm

theorem single_row_isolated (q : ℤ) (h : ∀ i j, H i j → j = q) (n : ℤ) :
    IsolatedAt H n := by
  intro j a r _
  have := h _ _ a
  constructor <;> intro e <;> have := h _ _ e <;> omega

theorem single_column_isolated (p : ℤ) (h : ∀ i j, H i j → i = p) (n : ℤ) :
    IsolatedAt H n := by
  intro j a r _
  have := h _ _ a
  constructor <;> intro e <;> have := h _ _ e <;> omega
end Oka.Grauert.Hyper.Pages
