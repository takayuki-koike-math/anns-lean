module

public import Oka.EvaluatedLifting

/-! For a finite base projection, lifting on saturated opens suffices to factor a sheaf morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {D F : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {j : TopCat.of X ⟶ TopCat.of Y}
variable {U W : Opens X} {P Q : Opens Y} {V : Opens Z}
variable {σ : S ⟶ direct F j} {γ : D ⟶ F}

variable {k : TopCat.of Y ⟶ TopCat.of Z}

/-- Lifts on whole inverse images after shrinking the base. -/
def LiftsOver (γ : D ⟶ F) (σ : S ⟶ direct F j) (k : TopCat.of Y ⟶ TopCat.of Z)
    (V : Opens Z) : Prop :=
  ∀ L : Opens Z, L ≤ V → ∀ (t : Coeff S (pre k L)) (z : Z), z ∈ L →
    ∃ (B : Opens Z) (b : B ≤ L), z ∈ B ∧ ∃ a,
      part γ (pre j (pre k B)) a = pull σ _ (ρ S (pre_le k b) t)

theorem LiftsOver.lifts [T2Space Y] (l : LiftsOver γ σ k V) (fin : FiniteOver k)
    (m : ∀ x, k (j x) ∈ V) (hi : ∀ U, Function.Injective (part γ U)) : Lifts γ σ := by
  refine ⟨hi,fun P s => glue_lifts hi _ ?_⟩
  intro x
  obtain ⟨L,i,d,t,W,r,u,w,e,_⟩ := extend_zero fin (m x.val) x.property s
  obtain ⟨B,b,h,a,p⟩ := l L i t _ d
  let Q := W ⊓ pre k B
  let v : Q ≤ W := inf_le_left
  let n : Q ≤ pre k B := inf_le_right
  have c : ρ S n (ρ S (pre_le k b) t) = ρ S (v.trans r) s := by
    exact (rr n (pre_le k b) t).trans ((rr v u t).symm.trans
      ((congrArg (ρ S v) e).trans (rr v r s)))
  refine ⟨pre j Q,pre_le j (v.trans r),⟨w,h⟩,ρ D (pre_le j n) a,?_⟩
  exact (part_res γ (pre_le j n) a).symm.trans
    ((congrArg (ρ F (pre_le j n)) p).trans ((pull_res σ n _).trans
      ((congrArg (pull σ Q) c).trans (pull_res σ (v.trans r) s).symm)))
end Oka.Grauert.Evaluated
