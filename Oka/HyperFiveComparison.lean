module

public import Oka.HyperDiagramBoundary
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-! A five-lemma test using three consecutive exact pairs, with the four commutative squares given separately. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 157000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
open ComposableArrows
variable {A B M D E A' B' M' D' E' : C}
variable {a : A ⟶ B} {b : B ⟶ M} {c : M ⟶ D} {d : D ⟶ E}
variable {p : A' ⟶ B'} {q : B' ⟶ M'} {r : M' ⟶ D'} {s : D' ⟶ E'}

theorem chain_exact (h : (mk₂ a b).Exact) (i : (mk₂ b c).Exact) (j : (mk₂ c d).Exact) :
    (mk₄ a b c d).Exact := by
  apply exact_of_δ₀
  · exact h
  apply exact_of_δ₀
  · exact i
  · exact j

theorem five (w : A ⟶ A') (x : B ⟶ B') (y : M ⟶ M') (z : D ⟶ D') (t : E ⟶ E')
    (h : (mk₂ a b).Exact) (i : (mk₂ b c).Exact) (j : (mk₂ c d).Exact)
    (H : (mk₂ p q).Exact) (I : (mk₂ q r).Exact) (J : (mk₂ r s).Exact)
    (u₀ : a ≫ x = w ≫ p) (u₁ : b ≫ y = x ≫ q) (u₂ : c ≫ z = y ≫ r)
    (u₃ : d ≫ t = z ≫ s)
    (h₀ : Epi w) (h₁ : IsIso x) (h₃ : IsIso z) (h₄ : Mono t) : IsIso y :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (chain_exact h i j) (chain_exact H I J)
    (homMk₄ w x y z t u₀ u₁ u₂ u₃) h₀ h₁ h₃ h₄
end Oka.Grauert.Hyper.Exchange
