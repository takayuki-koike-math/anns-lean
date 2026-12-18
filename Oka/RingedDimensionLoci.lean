module

public import Oka.RingedDimensionDefinitions

/-! The four dimension loci have local holomorphic equations on ringed complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

theorem space_locus (q : ℕ) :
    a.analytic.Equations {x | q ≤ a.spaceDim x} := by
  apply a.analytic.analytic_iff.mpr
  have e : {x | q ≤ a.spaceDim x} = locus a.analytic.functions univ q := by
    ext x
    rw [mem_ofPred_eq,a.spaceDim_eq]
    exact ⟨fun t => ⟨trivial,t⟩,And.right⟩
  rw [e]
  exact locus_analytic a.analytic.atlas (analytic_univ _) (WithBot.bot_lt_coe _)

theorem module_locus (t : Coherent R M) (q : ℕ) :
    a.analytic.Equations {x | q ≤ a.moduleDim M x} :=
  a.analytic.analytic_iff.mpr
    (LocalDimension.stalkDim_analytic d a.analytic.atlas t a.analytic.thick q)

include m

theorem dimension_inequality (x : X) :
    a.spaceDim x ≤ b.spaceDim (f x) + a.relativeDim b (σ := σ) x :=
  LocalDimension.stalk_lower (a.analytic.lift b.analytic m) a.analytic.atlas b.analytic.atlas x

theorem module_inequality (t : Coherent R M) (x : X) :
    a.moduleDim M x ≤ b.spaceDim (f x) + a.fibreModuleDim b m M x :=
  LocalDimension.module_lower d (a.analytic.lift b.analytic m) a.analytic.atlas b.analytic.atlas t x

theorem relative_locus (q : ℕ) :
    a.analytic.Equations {x | q ≤ a.relativeDim b (σ := σ) x} := by
  apply a.analytic.analytic_iff.mpr
  have e : {x | q ≤ a.relativeDim b (σ := σ) x} =
      LocalDimension.stratum a.analytic.functions f univ q := by
    ext x
    rw [mem_ofPred_eq,a.relativeDim_eq b m,LocalDimension.stratum,mem_ofPred_eq,univ_inter]
    exact ⟨fun t => ⟨trivial,t⟩,And.right⟩
  rw [e]
  exact LocalDimension.stratum_analytic a.analytic.atlas b.analytic.atlas
    (a.analytic.hol b.analytic m) (analytic_univ _) q

theorem fibre_locus (t : Coherent R M) (q : ℕ) :
    a.analytic.Equations {x | q ≤ a.fibreModuleDim b m M x} :=
  a.analytic.analytic_iff.mpr (LocalDimension.fibreDim_analytic d
    (a.analytic.lift b.analytic m) a.analytic.atlas b.analytic.atlas t q)
end Oka.Grauert.Ringed.IsComplexSpace
