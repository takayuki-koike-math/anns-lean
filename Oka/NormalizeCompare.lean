module

public import Oka.NormalizeFibreCutoff

/-! Compare another normalization with the canonical construction and recover all its fibre values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

namespace IsNormalization

def compare : TopCat.of Y ⟶ TopCat.of (Branch A) :=
  factor h.target h.source u (dense_of_regular h.dense) h.normal

def compareMap : Grauert.Map B (functions A) h.compare :=
  factorMap h.target h.source u (dense_of_regular h.dense) h.normal

theorem compare_base (q : Y) : (h.compare q).base = j q :=
  factor_base h.target h.source u (dense_of_regular h.dense) h.normal q

theorem compare_projection : h.compare ≫ projection A = j :=
  factor_projection h.target h.source u (dense_of_regular h.dense) h.normal

theorem compare_val (t : ∀ y, j y = j q → Hol B y r) :
    (h.compare q).val (r ∘ h.choose) = r q := by
  have k : Weak A (h.compare q).base (r ∘ h.choose) := by
    rw [h.compare_base]
    exact h.weak t
  apply eq_of_dense (f := fun y => (h.compare y).val (r ∘ h.choose))
    h.dense ((continuous_val k).comp h.compare.hom.continuous.continuousAt) (t q rfl).continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h.compare.hom.continuous.continuousAt.eventually (near_weak k)] with y hy hr
  have i : (h.compare y).base ∈ reg A := by rw [h.compare_base]; exact hr
  exact ((h.compare y).eval_hol (hy.hol i)).trans (congrArg r
    ((congrArg h.choose (h.compare_base y)).trans (h.choose_reg hr)))

end IsNormalization
end Oka.Grauert.Normalize
