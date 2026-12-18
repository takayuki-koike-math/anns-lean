module

public import Oka.RingedDimensionTheorem

/-! Only points of the support contribute to relative dimension bounds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
open scoped ENat
open AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M : SheafOfModules.{0} R} {x : X} {n q : ℕ}

theorem fibre_le_module (t : Coherent R M) (x : X) :
    a.fibreModuleDim b m M x ≤ a.moduleDim M x := by
  rw [a.fibreModuleDim_eq b m t,a.moduleDim_eq t]
  exact localDim_mono _ (Eventually.of_forall fun _ v => v.1)

theorem mem_of_fibre (t : Coherent R M) (h : q ≤ a.fibreModuleDim b m M x) :
    x ∈ moduleSupport M := by
  apply (LocalDimension.stalkDim_ne_bot a.analytic.thick d a.analytic.atlas t).mp
  have l := h.trans (a.fibre_le_module b m t x)
  exact fun e => WithBot.natCast_ne_bot q (le_bot_iff.mp (l.trans_eq e))

theorem fibre_bound_support (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, a.relativeDim b (σ := σ) x ≤ n) (x : X) :
    a.fibreModuleDim b m M x ≤ n := by
  by_cases e : x ∈ moduleSupport M
  · exact (a.fibreModule_le b m t x).trans (l x e)
  · exact (a.fibre_le_module b m t x).trans
      ((show a.moduleDim M x = ⊥ from LocalDimension.stalkDim_off a.analytic.thick d e).le.trans
        bot_le)

include a b m in
theorem vanish_support (p : ProperSupport f M) (s : SeparatedOnSupport f M)
    (t : Coherent R M) (l : ∀ x ∈ moduleSupport M, a.relativeDim b (σ := σ) x ≤ n)
    (h : n < q) : IsZero (((direct σ).rightDerived q).obj M) :=
  a.vanish b m p s t (a.fibre_bound_support b m t l) h
end Oka.Grauert.Ringed.IsComplexSpace
