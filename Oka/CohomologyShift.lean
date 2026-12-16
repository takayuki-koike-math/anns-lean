module

public import Oka.CohomologyScalars
public import Oka.CechColumns

/-! Dimension shift identifies Ext cohomology with global syzygy sections modulo boundaries, including the scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}



open Resolution
variable (J : InjectiveResolution M)

theorem term_acyclic (j n : ℕ) : Subsingleton ((under (term J j)).H (n+1)) :=
  flasque_acyclic n (flasque (term J j))

abbrev δ (j n : ℕ) : (under (syz J (j+1))).H n →+ (under (syz J j)).H (n+1) :=
  Sheaf.H.δ (under_exact (row_exact J j)) n (n+1) rfl

theorem delta_onto (j n : ℕ) : Function.Surjective (δ J j n) := by
  intro x
  exact Sheaf.H.longSequence_exact₁ (under_exact (row_exact J j)) x
    ((term_acyclic J j n).elim _ _) rfl

theorem delta_inj (j n : ℕ) : Function.Injective (δ J j (n+1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₃ (under_exact (row_exact J j)) x rfl hx
  rw [(term_acyclic J j n).elim y 0,map_zero]

theorem shift (j n k : ℕ) (h : n+1+j = k) :
    ∃ e : (under (syz J j)).H (n+1) ≃+ (under M).H k,
      ∀ (a : Coeff R ⊤) x, e (Sheaf.H.map (mult _ a) (n+1) x) =
        Sheaf.H.map (mult _ a) k (e x) := by
  induction j generalizing n with
  | zero =>
    subst k
    exact ⟨AddEquiv.refl _,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih (n+1) (by omega)
    let d := AddEquiv.ofBijective (δ J j (n+1)) ⟨delta_inj J j n,delta_onto J j (n+1)⟩
    refine ⟨d.trans e,fun a x => ?_⟩
    change e (δ J j _ (Sheaf.H.map (mult _ a) _ x)) = _
    exact (congrArg e (delta_smul a (row_exact J j) (n+1) x)).trans
      (he a (δ J j (n+1) x))

end Oka.Grauert.Serre
