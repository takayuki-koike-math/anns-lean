module

public import Oka.HyperSupport

/-! At each support point some ordinary derived term on the same diagonal attains at least the output stalk dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open Filter AnalyticDimension
open scoped ENat
universe v u w w'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {c : ℂ →+* Coeff S ⊤}
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] [EnoughInjectives C]
variable (F : C ⥤ SheafOfModules.{0} S) [F.Additive]

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem dimension_test (b : IsComplexSpace S c) (y : Y) (d : WithBot ℕ∞) (u : ⊥ < d) :
    ExactMiddle (fun N : SheafOfModules.{0} S =>
      localDim b.analytic.functions (moduleSupport N) y < d) where
  zero := by
    intro N e
    have a : y ∉ moduleSupport N := (off_test S y).zero e
    rw [← b.moduleDim_eq (coherent_zero b.analytic.coherent e),IsComplexSpace.moduleDim,
      LocalDimension.stalkDim_off b.analytic.thick c a]
    exact u
  of_iso := fun e h => by rw [Locality.support_iso e]; exact h
  exact := by
    intro T h l r
    have a : moduleSupport T.X₂ ⊆ moduleSupport T.X₁ ∪ moduleSupport T.X₃ := by
      intro z k
      by_contra v
      exact (Reduction.exact_support h (fun a => v (Or.inl a)) (fun a => v (Or.inr a))) k
    apply lt_of_le_of_lt (localDim_mono _ (Eventually.of_forall fun _ j => a j))
    rw [localDim_union]
    exact max_lt l r

theorem dimension_witness (b : IsComplexSpace S c) (M : DerivedCategory.Plus C) (a n : ℤ) [M.IsGE a]
    (h : ∀ i : ℤ, a ≤ i → i ≤ n → ∀ q : ℕ, i + q ≤ n + 1 →
      Coherent S ((F.rightDerived q).obj (coh M i))) (y : Y)
    (v : y ∈ moduleSupport ((derivedH F n).obj M)) :
    ∃ i : ℤ, a ≤ i ∧ i ≤ n ∧
      y ∈ moduleSupport ((F.rightDerived (n-i).toNat).obj (coh M i)) ∧
      b.moduleDim ((derivedH F n).obj M) y ≤
        b.moduleDim ((F.rightDerived (n-i).toNat).obj (coh M i)) y := by
  have e := b.stable_coherent.at_degree F M a n h
  have l : ⊥ < b.moduleDim ((derivedH F n).obj M) y :=
    bot_lt_iff_ne_bot.mpr ((LocalDimension.stalkDim_ne_bot b.analytic.thick c
      b.analytic.atlas e).mpr v)
  have d := dimension_test b y _ l
  obtain ⟨i,a',c',w⟩ := d.detect F M a n (not_lt.mpr (b.moduleDim_eq e y).le)
  have z := not_lt.mp w
  rw [← b.moduleDim_eq (h i a' c' (n-i).toNat (by omega))] at z
  refine ⟨i,a',c',?_,z⟩
  exact (LocalDimension.stalkDim_ne_bot b.analytic.thick c
    b.analytic.atlas (h i a' c' (n-i).toNat (by omega))).mp (lt_of_lt_of_le l z).ne'
end Oka.Grauert.Hyper
