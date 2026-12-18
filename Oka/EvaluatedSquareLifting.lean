module

public import Oka.EvaluatedSquareValues
public import Oka.EvaluatedExpansionLifting

/-! Local comparison of two direct images via a finite generating tuple and a commutative triangle over the base. -/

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
variable {Y : Type} [TopologicalSpace Y] {B : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {k : TopCat.of W ⟶ TopCat.of Y} {l : TopCat.of K ⟶ TopCat.of Y}
variable {u : B ⟶ direct (direct R p) k} {b : B ⟶ direct D l}
variable {V : Opens Y} {I : Type} [Fintype I]
variable {s : I → Coeff (direct R p) (pre k V)}

theorem square_generator (α : R ⟶ direct F a) (w : q ≫ j = a ≫ p)
    (m : ⊤ ≤ pre a (pre p P)) (s : Coeff R (pre p P))
    {t : Coeff D ⊤} (h : pull γ ⊤ t = ρ F m (pull α (pre p P) s)) :
    ∃ r, part γ (pre j P) r = pull (square α w) P s := by
  refine ⟨ρ D le_top t,?_⟩
  change pull γ (pre j P) (ρ D le_top t) = ρ F (cut w P) (pull α (pre p P) s)
  rw [← pull_res,h]
  exact rr (show pre q (pre j P) ≤ ⊤ from le_top) m _

theorem square_coefficient (α : R ⟶ direct F a) (w : q ≫ j = a ≫ p)
    (u : B ⟶ direct (direct R p) k) (b : B ⟶ direct D l) (c : Coeff B V)
    (i : pre j (pre k V) ≤ pre l V) (r : pre q (pre l V) ≤ pre a (pre p (pre k V)))
    (h : pull γ _ (pull b V c) = ρ F r (pull α _ (pull u V c))) :
    ∃ t, part γ (pre j (pre k V)) t = pull (square α w) _ (pull u V c) := by
  refine ⟨ρ D i (pull b V c),?_⟩
  change pull γ _ (ρ D i (pull b V c)) = ρ F (cut w (pre k V)) (pull α _ (pull u V c))
  rw [← pull_res,h,rr]

theorem square_lifts [T2Space W] (α : R ⟶ direct F a) (w : q ≫ j = a ≫ p)
    (h : Expansion u V s) (fin : FiniteOver k) (m : ∀ x, k (j x) ∈ V)
    (d : ∀ z, l z = k (j z)) (b : B ⟶ direct D l)
    (g : ∀ U, Function.Injective (pull γ U))
    (r : ∀ P : Opens Y, pre q (pre l P) ≤ pre a (pre p (pre k P)))
    (n : ∀ P (c : Coeff B P), pull γ _ (pull b P c) = ρ F (r P) (pull α _ (pull u P c)))
    (aV : ⊤ ≤ pre a (pre p (pre k V)))
    (z : ∀ i, ∃ t, pull γ ⊤ t = ρ F aV (pull α (pre p (pre k V)) (s i))) :
    Lifts γ (square α w) := by
  refine h.lifts fin m g ?_ ?_
  · intro i
    obtain ⟨t,e⟩ := z i
    exact square_generator α w aV (s i) e
  intro P _ c
  exact square_coefficient α w u b c (fun x hx => show l x ∈ P by rw [d]; exact hx)
    (r P) (n P c)
end Oka.Grauert.Evaluated
