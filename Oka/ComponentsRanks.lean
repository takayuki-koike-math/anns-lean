module

public import Oka.ComponentsMinimum
public import Oka.JointGenericFreeness

/-! Minimal numbers of generators of all higher direct images on a possibly nonreduced base. Properness on the support supplies a common local upper bound on the degrees. -/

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

abbrev ranks (q : ℕ) : Y → ℕ := LocalRank.size D c (Parameter.image u M q)

include a b hf hM hc

theorem rank_conditions : RankConditions B (ranks u M c) where
  analytic i := LocalRank.analytic D c _ b hc (grauert_on_support u a b hf hM i.1) (i.2+1)
  vanishes p := by
    obtain ⟨V,m,hp,t⟩ := ImageRank.finite_window u M p a b hf hM
    refine ⟨m,?_⟩
    filter_upwards [V.isOpen.mem_nhds hp] with y hy q hq
    exact (constant_of_near D c _ y b hc (t y hy q hq)).self_of_nhds

theorem profile (t : AnalyticSubset B P) (r : Irreducible B P) :
    ∃ Z, AnalyticSubset B Z ∧ Z ⊆ P ∧ closure (P \ Z) = P ∧
      ∀ y ∈ P, y ∉ Z ↔ ∀ q, ranks u M c q y = least (ranks u M c) P q :=
  generic _ (rank_conditions u M c a b hf hM hc) b t r

theorem finite_profile (k : P.Nonempty) :
    ∃ m : ℕ, ∀ q ≥ m, least (ranks u M c) P q = 0 := by
  obtain ⟨y,hy⟩ := k
  obtain ⟨m,t⟩ := (rank_conditions u M c a b hf hM hc).vanishes y
  exact ⟨m,fun q hq => Nat.eq_zero_of_le_zero ((least_le _ hy _).trans
    (t.self_of_nhds q hq).le)⟩
end Oka.Grauert.Components
