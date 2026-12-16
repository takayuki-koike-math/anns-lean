module

public import Oka.FiniteCohomology
public import Oka.PointQuotient

/-! Dimension shift for a finite map, with morphisms of the short exact rows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}


def arrow (a : F ⟶ G) : step F ⟶ step G := by
  let b := Injective.factorThru (a ≫ Injective.ι G) (Injective.ι F)
  have he : a ≫ Injective.ι G = Injective.ι F ≫ b := (Injective.comp_factorThru _ _).symm
  refine ShortComplex.homMk a b (cokernel.map _ _ a b he) he ?_
  change b ≫ cokernel.π (Injective.ι G) = cokernel.π _ ≫ cokernel.map _ _ a b he
  simp

def pushArrow (f : TopCat.of X ⟶ TopCat.of Y) {S T : ShortComplex (AbSheaf X)}
    (a : S ⟶ T) : S.map (directAb f) ⟶ T.map (directAb f) :=
  ShortComplex.homMk ((directAb f).map a.τ₁) ((directAb f).map a.τ₂) ((directAb f).map a.τ₃)
    (by simp only [ShortComplex.map_f,← Functor.map_comp,a.comm₁₂])
    (by simp only [ShortComplex.map_g,← Functor.map_comp,a.comm₂₃])

theorem delta_iff {S : ShortComplex (AbSheaf X)} (h : S.ShortExact) {n : ℕ}
    (x : S.X₃.H n) : Sheaf.H.δ h n (n+1) rfl x = 0 ↔ ∃ y, Sheaf.H.map S.g n y = x := by
  refine ⟨Sheaf.H.longSequence_exact₃ h x rfl,?_⟩
  rintro ⟨y,rfl⟩
  exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
    ((Sheaf.H.longSequence_exact h n (n+1) rfl).zero 1)) y

variable [T2Space X] (h : FiniteOver f)

theorem pushed_delta (F : AbSheaf X) (n : ℕ) :
    Function.Surjective (Sheaf.H.δ (directAb_exact h (step_exact F)) n (n+1) rfl) := by
  have hz := flasque_acyclic n (push_flasque f (inj_flasque (Injective.under F)))
  intro x
  exact Sheaf.H.longSequence_exact₁ (directAb_exact h (step_exact F)) x (hz.elim _ _) rfl

end Oka.Grauert.FiniteComparison
