module

public import Oka.HyperFiltrationEdges

/-! A support criterion preventing higher differentials on one given diagonal of a spectral sequence. -/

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

def Confined (E : E₂CohomologicalSpectralSequence D) (H : ℤ → ℤ → Prop) : Prop :=
  ∀ p q, ¬ H p q → IsZero ((E.page 2).X (p,q))

def IsolatedAt (H : ℤ → ℤ → Prop) (n : ℤ) : Prop :=
  ∀ q, H (n-q) q → ∀ r : ℤ, 2 ≤ r →
    ¬ H (n-q-r) (q+r-1) ∧ ¬ H (n-q+r) (q+1-r)

def SingleAt (H : ℤ → ℤ → Prop) (n q : ℤ) : Prop :=
  ∀ i, H (n-i) i → i = q

theorem IsolatedAt.parity {v : ℤ}
    (h : ∀ p q, H p q → (p+q)%2 = v) (n : ℤ) : IsolatedAt H n := by
  intro q a r _
  have := h _ _ a
  constructor <;> intro e <;> have := h _ _ e <;> omega

theorem IsolatedAt.neighbors (t : ∀ i j, H i j → i+j ≠ n-1 ∧ i+j ≠ n+1) :
    IsolatedAt H n := by
  intro q _ r _
  exact ⟨fun a => (t _ _ a).1 (by omega),fun b => (t _ _ b).2 (by omega)⟩

variable (u : Confined E H)
include u

theorem Confined.zero (p q r : ℤ) (hr : 2 ≤ r) (h : ¬ H p q) :
    IsZero ((E.page r hr).X (p,q)) :=
  pages_zero _ _ (u p q h) r hr

theorem Confined.stops (h : IsolatedAt H n) (q : ℤ) : StopsAt E 2 (n-q) q := by
  intro r hr _
  by_cases e : H (n-q) q
  · have v := h q e r hr
    exact ⟨(u.zero _ _ r hr v.1).eq_of_src _ _,(u.zero _ _ r hr v.2).eq_of_tgt _ _⟩
  · exact ⟨(u.zero _ _ r hr e).eq_of_tgt _ _,(u.zero _ _ r hr e).eq_of_src _ _⟩
end Oka.Grauert.Hyper.Pages
