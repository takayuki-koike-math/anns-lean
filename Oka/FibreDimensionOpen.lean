module

public import Oka.FibreDimensionSubset

/-! Open immersions preserve the local dimension of every analytic subset, even with nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension
open scoped ENat

theorem open_preimage (j : W ⟶ X) (h : OpenImmersion j)
    {E : Set X} (a : AnalyticSubset X.A E) (x : W) :
    localDim W.A (j.base ⁻¹' E) x = localDim X.A E (j.base x) := by
  let P := equations a
  have e : P.locus = E := equations_locus a
  rw [← e,← ClosedIdeal.inverse_locus,closed_dimension,closed_dimension]
  let u := RingEquiv.ofBijective (j.stalkMap x) (h.stalk x)
  apply Eq.symm
  apply ringKrullDim_eq_of_ringEquiv
  exact Ideal.quotientEquiv _ _ u rfl

theorem not_onSet_one (f : X ⟶ Y) {E : Set X} (a : AnalyticSubset X.A E)
    {x : X} (r : x ∈ E) : x ∉ onSet f E 1 ↔
      ∀ᶠ z in 𝓝 x, z ∈ E → f.base z = f.base x → z = x := by
  have h := AnalyticSets.inter a (analytic_set f x)
  have e := AnalyticDimension.isolated_iff X.atlas h x
  have q : (∀ᶠ z in 𝓝 x, z ∈ E ∩ fibreSet f x → z = x) ↔
      ∀ᶠ z in 𝓝 x, z ∈ E → f.base z = f.base x → z = x :=
    eventually_congr (Eventually.of_forall fun _ => and_imp)
  rw [← q,e]
  obtain ⟨n,u⟩ := localDim_finite X.atlas (show x ∈ E ∩ fibreSet f x from ⟨r,rfl⟩)
  change (¬ (x ∈ E ∧ (1 : ℕ) ≤ localDim X.A (E ∩ fibreSet f x) x)) ↔ _
  rw [u,and_iff_right r,Nat.cast_le,← Nat.cast_zero (R := WithBot ℕ∞),Nat.cast_le]
  omega
end Oka.Grauert.AnalyticSpace.FibreDimension
