module

public import Oka.EvaluatedLifting

/-! The map between direct images along a commutative square, computed on sections without changing their domains implicitly. -/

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
variable (α : R ⟶ direct F a) (w : q ≫ j = a ≫ p)

theorem bijective_res {U V : Opens X} (i : U ≤ V) (u : V ≤ U) :
    Function.Bijective (ρ R i) := by
  have t := le_antisymm i u
  subst U
  exact Function.bijective_iff_has_inverse.mpr ⟨id,fun x => ρ_id x,fun x => ρ_id x⟩

include w in
theorem square_point (x : L) : j (q x) = p (a x) :=
  congrArg (fun r : TopCat.of L ⟶ TopCat.of W => r x) w

theorem cut (w : q ≫ j = a ≫ p) (P : Opens W) : pre q (pre j P) ≤ pre a (pre p P) :=
  fun x h => show p (a x) ∈ P by rw [← square_point w]; exact h

def square (α : R ⟶ direct F a) (w : q ≫ j = a ≫ p) :
    direct R p ⟶ direct (direct F q) j where
  hom := {
    app P := RingCat.ofHom ((ρ F (cut w P.unop)).comp (pull α (pre p P.unop)))
    naturality := by
      intro P Q i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      change ρ F (cut w Q.unop) (pull α _ (ρ R (pre_le p i.unop.le) s)) =
        ρ F (pre_le q (pre_le j i.unop.le)) (ρ F (cut w P.unop) (pull α _ s))
      rw [← pull_res,rr,rr] }

theorem square_apply (P : Opens W) (s : Coeff R (pre p P)) :
    pull (square α w) P s = ρ F (cut w P) (pull α (pre p P) s) := rfl

theorem square_bijective (m : ∀ x, p x ∈ range j → x ∈ range a)
    (h : ∀ U : Opens X, (U : Set X) ⊆ range a → Function.Bijective (pull α U))
    (b : (P : Set W) ⊆ range j) : Function.Bijective (pull (square α w) P) :=
  (bijective_res (R := F) (cut w P)
    (fun x l => show j (q x) ∈ P by rw [square_point w]; exact l)).comp
    (h (pre p P) (fun x l => m x (b l)))

theorem square_top (s : Coeff R ⊤) :
    pull (square α w) ⊤ s = pull α ⊤ s := ρ_id (pull α ⊤ s)
end Oka.Grauert.Evaluated
