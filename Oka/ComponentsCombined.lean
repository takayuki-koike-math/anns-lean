module

public import Oka.ComponentsRanks

/-! A common locally finite family records the images of support components and all rank thresholds of the higher direct images. -/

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

theorem sum_local {I J : Type} {G : I → Set Y} {L : J → Set Y}
    (l : LocallyFinite G) (e : LocallyFinite L) : LocallyFinite (Sum.elim G L) := by
  intro y
  obtain ⟨U,u,h⟩ := l y
  obtain ⟨V,v,k⟩ := e y
  refine ⟨U ∩ V,inter_mem u v,((h.image Sum.inl).union (k.image Sum.inr)).subset ?_⟩
  rintro (i|j) ⟨x,hx,t⟩
  · exact Or.inl ⟨i,⟨x,hx,t.1⟩,rfl⟩
  exact Or.inr ⟨j,⟨x,hx,t.2⟩,rfl⟩

abbrev conditions :=
  Sum.elim (views f A (moduleSupport M)) (threshold (ranks u M c))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
include a b hf hM hc

theorem combined_local : LocallyFinite (conditions u M c) :=
  sum_local (locally_finite_image a (support_analytic_thickening T a hM) hf)
    (locally_finite_thresholds _ (rank_conditions u M c a b hf hM hc))

theorem combined_analytic : ∀ i, AnalyticSubset B (conditions u M c i) := by
  rintro (Z|i)
  · exact analytic g a b (support_analytic_thickening T a hM) hf Z
  exact (rank_conditions u M c a b hf hM hc).analytic i

def filtration (n : ℕ) := level (conditions u M c) B Set.univ n

def stratum (n : ℕ) := layer (conditions u M c) B Set.univ n

theorem closed_levels (n : ℕ) : AnalyticSubset B (filtration u M c n) :=
  level_analytic _ (combined_local u M c a b hf hM hc) (combined_analytic u M c a b hf hM hc)
    b (analytic_univ B) n

theorem finite_on_compact (k : IsCompact K) :
    ∃ (n : ℕ) (V : Opens Y), K ⊆ V ∧ ∀ m ≥ n, Disjoint (filtration u M c m) (V : Set Y) :=
  terminates _ (combined_local u M c a b hf hM hc) (combined_analytic u M c a b hf hM hc)
    b (analytic_univ B) k
end Oka.Grauert.Components
