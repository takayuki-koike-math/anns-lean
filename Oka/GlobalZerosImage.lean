module

public import Oka.GlobalZerosComponents

/-! For any proper holomorphic map to a Stein space, including positive-dimensional fibres, the principal and finite global Nullstellensätze are equivalent to a closed discrete image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : IsProperMap f)

include u a b H hf
theorem proper_iff :
    Principal (unthick A) ↔ Remmert.Isolated (range f) :=
  (cover_iff (Convexity.proper_to_stein u hf H) a).trans (proper_image u a b H hf)

theorem finite_iff_image :
    AllFinite (unthick A) ↔ Remmert.Isolated (range f) :=
  (convex_all (Convexity.proper_to_stein u hf H) a).symm.trans (proper_iff u a b H hf)

theorem counterexample_of_image (h : ¬Remmert.Isolated (range f)) :
    ∃ v w : A.Global, (∀ x, A.val v x = 0 → A.val w x = 0) ∧ ∀ n : ℕ, ¬v ∣ w ^ n := by
  have t := mt (proper_iff u a b H hf).mp h
  unfold Principal at t
  push Not at t
  obtain ⟨v,w,e,k⟩ := t
  refine ⟨v,w,e,fun n hn => k (n+1) (Nat.succ_pos n) ?_⟩
  rw [pow_succ]
  exact dvd_mul_of_dvd_left hn w
end Oka.Grauert.GlobalZeros
