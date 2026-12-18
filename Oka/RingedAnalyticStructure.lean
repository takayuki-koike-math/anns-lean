module

public import Oka.RingedAnalyticEvaluation
public import Oka.GrauertLocalCoherence
public import Oka.NullGenerators

/-! The analytic reduction and the nilpotent thickening recovered from complex ringed charts. Both structure sheaves and the full vanishing ideal are coherent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}
variable (b : LocallyAnalytic S c)

abbrev functions := b.evaluated.functions
abbrev thick : Thickening S b.functions := b.covered.thick

theorem atlas : Atlas b.functions := by
  apply LocalEmbeddings.atlas_of_local
  apply SteinFactor.embeddings_of_cover
  intro y
  obtain ⟨K,j,τ,i,a,x,rfl⟩ := b.covered y
  obtain ⟨U,_,h,H⟩ := K.atlas x ⊤ trivial
  obtain ⟨V,e,k⟩ := i.chart.stein_image H
  refine ⟨V,?_,k⟩
  change j x ∈ (V : Set Y)
  rw [e]
  exact ⟨x,h,rfl⟩

include b in
theorem locallyCompact : LocallyCompactSpace Y := b.atlas.locallyCompact

include b in
theorem coherent : Coherent S (SheafOfModules.unit S) := b.covered.coherent

theorem reduction_coherent :
    Coherent b.functions.R (SheafOfModules.unit b.functions.R) :=
  b.atlas.structure_coherent

abbrev ideal (E : Set Y) := Nullstellensatz.sheaf b.thick E

theorem ideal_coherent {E : Set Y} (h : AnalyticSubset b.functions E) :
    Coherent S (b.ideal E) :=
  Nullstellensatz.coherent b.thick b.atlas b.coherent h

theorem nilradical_coherent : Coherent S (b.ideal Set.univ) :=
  b.ideal_coherent (analytic_univ _)

theorem eval_residue {y : Y} (t : stalk S y) : StalkRing.eval b.thick y t = b.residue y t := by
  obtain ⟨P,_,h,s,rfl⟩ := StalkRing.repr t (show y ∈ (⊤ : Opens Y) from trivial)
  rw [eval_germ]
  rfl

theorem unit_iff {y : Y} (t : stalk S y) : IsUnit t ↔ b.residue y t ≠ 0 := by
  rw [← b.eval_residue]
  exact StalkRing.unit_iff b.thick b.atlas t
end Oka.Grauert.Ringed.LocallyAnalytic
