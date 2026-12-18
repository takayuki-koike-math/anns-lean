module

public import Oka.IdealMapsNatural

/-! Exact support of a quotient by an arbitrary ideal system, by Nakayama at each point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

include D in
theorem Presents.support_eq (b : Atlas B) {v : M ⟶ N} (h : Presents c P v)
    (hM : M.IsFiniteType) (hN : N.IsFiniteType) :
    moduleSupport N = moduleSupport M ∩ zeros P := by
  have := h.1
  refine Subset.antisymm (subset_inter (epi_support M v) (h.support c hN)) ?_
  rintro y ⟨hy,hp⟩
  by_contra he
  let _ := StalkRing.ring D y
  let _ := structureAt c M y
  apply (Adic.stalk_zero_iff c y hM).mp _ hy
  apply StalkModule.nakayama c M y D b hM _ ((zeros_iff D b P y).mp hp) 0
  intro x
  rw [zero_add,pow_one]
  exact (h.2 y x).mp (germ_zero c he _)

include D in
theorem Local.support_eq (b : Atlas B) (h : Local P) (hM : Coherent S M) :
    moduleSupport (quotient c P M) = moduleSupport M ∩ zeros P :=
  (h.presents D c hM.1).support_eq D c b hM.1 (h.coherent D c hM).1

theorem power_le (P : Ideals S) {n m : ℕ} (h : n ≤ m) :
    power D P m ≤ power D P n := by
  intro y
  let _ := StalkRing.ring D y
  exact Ideal.pow_le_pow_right h
end Oka.Grauert.IdealFamily
