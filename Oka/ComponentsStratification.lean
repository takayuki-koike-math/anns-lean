module

public import Oka.ComponentsCombined

/-! The analytic filtration simultaneously controls ranks in every degree and the list of components of the support met by the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (c : ℂ →+* Coeff S ⊤) {p : Y} {P E K : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b hf hM hc

theorem unique_stratum (p : Y) : ∃! n, p ∈ stratum u M c n :=
  unique_layer _ (combined_local u M c a b hf hM hc) (combined_analytic u M c a b hf hM hc)
    b (analytic_univ B) (Set.mem_univ p)

theorem strata : LocallyFinite (stratum u M c) ∧
    ∀ n, IsLocallyClosed (stratum u M c n) ∧ closure (stratum u M c n) = filtration u M c n := by
  have l := combined_local u M c a b hf hM hc
  have t := combined_analytic u M c a b hf hM hc
  exact ⟨finite_layers _ l t b (analytic_univ B),fun n =>
    ⟨locally_closed _ l t b (analytic_univ B) n,layer_closure _ l t b (analytic_univ B) n⟩⟩

variable {n : ℕ} (hp : p ∈ stratum u M c n)
include hp

theorem simultaneous :
    ∀ᶠ y in 𝓝 p, y ∈ filtration u M c n →
      (∀ Z : components A (moduleSupport M), (∃ x ∈ Z.val, f x = y) ↔ ∃ x ∈ Z.val, f x = p) ∧
        ∀ q, ranks u M c q y = ranks u M c q p := by
  have e := stratifies _ (combined_local u M c a b hf hM hc)
    (combined_analytic u M c a b hf hM hc) b (analytic_univ B) n hp
  filter_upwards [e] with y k h
  exact ⟨fun Z => k h (.inl Z),(same _).mp fun i => k h (.inr i)⟩

omit a b hf hM hc [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem on_component (t : P ∈ components B (filtration u M c n)) (i : p ∈ P) :
    (∀ Z : components A (moduleSupport M),
      (∃ x ∈ Z.val, f x = p) ↔ P ⊆ f '' Z.val) ∧
    ∀ q, ranks u M c q p = least (ranks u M c) P q := by
  have d := avoid_boundary (conditions u M c) t i hp.2
  have e := (outside (conditions u M c) P i).mp (fun k => d (Or.inl k))
  exact ⟨fun Z => e (.inl Z),(minimum _ i).mp
    ((outside _ _ i).mpr fun j => e (.inr j))⟩
end Oka.Grauert.Components
