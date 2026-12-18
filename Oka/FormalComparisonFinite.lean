module

public import Oka.FormalComparisonGlobal
public import Oka.FormalComparisonUniform

/-! The global cokernel in all prescribed degrees with a common finite obstruction support can be recovered from two finite orders on that set. Its dimension is a sum of ranks of finite-dimensional maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

variable {F : Set Y} {Q : ℕ → Prop} (i : ∀ j, Q j → locus u w j ⊆ F)
include a b H hf hM hk hN hc i

theorem global_two_orders (he : F.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ l : ℕ, ∀ k ≥ l, ∀ j, Q j →
      Nonempty (↥(quotientSpace u w j c) ≃ₗ[ℂ]
        ((y : F) → (pointArrow u w j c y.val b k n).range)) := by
  obtain ⟨r,e⟩ := FormalComparison.uniform u w c a b hf hM hk hN hc i he
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨l,t⟩ := e n hn
  refine ⟨l,fun k h j hj => ?_⟩
  exact ⟨(stalks u w j c a b H hf hM hk hN (i j hj) (Leray.isolated_of he.isClosed he.isDiscrete)).trans
    (LinearEquiv.piCongrRight fun y => Classical.choice
      (iso_at u w j c y.val a b (t k h j hj y).1 (t k h j hj y).2))⟩

theorem rank_sum (he : F.Finite) :
    let _ := he.fintype
    ∃ r : ℕ, ∀ n ≥ r, ∃ l : ℕ, ∀ k ≥ l, ∀ j, Q j →
      Module.finrank ℂ (quotientSpace u w j c) = ∑ y : F, rank u w j c y.val b k n := by
  let _ := he.fintype
  obtain ⟨r,e⟩ := FormalComparison.uniform u w c a b hf hM hk hN hc i he
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨l,t⟩ := e n hn
  refine ⟨l,fun k h j hj => ?_⟩
  rw [codimension u w j c a b H hf hM hk hN hc (i j hj) he]
  exact Finset.sum_congr rfl (fun y _ =>
    (Classical.choice (iso_at u w j c y.val a b (t k h j hj y).1 (t k h j hj y).2)).finrank_eq)
end Oka.Grauert.FormalComparison
