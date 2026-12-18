module

public import Oka.EvaluatedSquare
public import Oka.EvaluatedExpansion

/-! Compatibility of point values and constants for a factorization of the map on sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {L K X W : Type} [TopologicalSpace L] [TopologicalSpace K]
variable [TopologicalSpace X] [TopologicalSpace W]
variable {a : TopCat.of L ⟶ TopCat.of X} {q : TopCat.of L ⟶ TopCat.of K}
variable {p : TopCat.of X ⟶ TopCat.of W} {j : TopCat.of K ⟶ TopCat.of W}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {D : TopCat.Sheaf RingCat.{0} (TopCat.of K)}
variable {F : TopCat.Sheaf RingCat.{0} (TopCat.of L)}
variable {P Q : Opens W}
variable {α : R ⟶ direct F a} {w : q ≫ j = a ≫ p} {γ : D ⟶ direct F q}
variable {b : Evaluated R} {e : Evaluated F} {c : Evaluated D}
variable {t : Evaluated (direct R p)}

theorem Lifts.values (l : Lifts γ (square α w)) (h : Function.Surjective q)
    (u : Values e b α) (v : Values e c γ) (r : Values b t (𝟙 (direct R p))) :
    Values c t l.arrow := by
  intro P s y
  obtain ⟨z,hz⟩ := h y.val
  obtain ⟨y,hy⟩ := y
  change q z = y at hz
  subst y
  let x : pre q (pre j P) := ⟨z,hy⟩
  let d : pre a (pre p P) := ⟨z,cut w P hy⟩
  refine (v _ _ x).symm.trans ?_
  have m : pull γ (pre j P) (pull l.arrow P s) = ρ F (cut w P) (pull α _ s) :=
    l.equation P s
  rw [m,e.res]
  refine (u (pre p P) s d).trans ((r P s ⟨a z,d.property⟩).trans ?_)
  exact congrArg (fun u : P => t.ev u s) (Subtype.ext (square_point w z).symm)

theorem Lifts.constant (l : Lifts γ (square α w)) {s : Coeff R ⊤} {a₀ : Coeff D ⊤}
    (h : pull α ⊤ s = pull γ ⊤ a₀) :
    pull l.arrow ⊤ s = a₀ :=
  l.inj _ ((l.equation ⊤ s).trans ((square_top α w s).trans h))
end Oka.Grauert.Evaluated
