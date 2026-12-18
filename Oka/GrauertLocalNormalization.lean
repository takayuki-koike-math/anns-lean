module

public import Oka.GrauertLocalHausdorff
public import Oka.GrauertLocalCoherence
public import Oka.NormalizeWeakCoherence
public import Oka.NormalizeDirect

/-! Oka III and coherence on the normalization of any reduced Hausdorff analytic space, with neither countability nor an independent local compactness hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}

variable [T2Space X]

theorem of_atlas (a : Atlas A) : IsNormalization (projectionMap A) :=
  let _ := a.locallyCompact
  normalization a

theorem IsNormalization.push_coherent [T2Space Y] {j : TopCat.of Y ⟶ TopCat.of X}
    {g : Grauert.Map B A j} (n : IsNormalization g) {M : SheafOfModules.{0} B.R}
    (h : Coherent B.R M) : Coherent A.R (push g.ringMap M) :=
  coherent_via_iso (zeroth g.ringMap _).symm
    (proper_coherent_hausdorff g n.source n.target n.proper h 0)

theorem direct_coherent (a : Atlas A) : Coherent A.R (imageModule A) :=
  (of_atlas a).push_coherent (of_atlas a).source.structure_coherent

theorem weak_coherent_hausdorff (a : Atlas A) : Coherent A.R (weakModule a) :=
  coherent_via_iso (moduleEquiv a).symm (direct_coherent a)

theorem oka_three (a : Atlas A) (E : Set X) (h : AnalyticSubset A E) :
    Coherent A.R (SheafOfModules.unit A.R) ∧ Coherent A.R (A.vanishingIdeal E) ∧
      Coherent A.R (weakModule a) :=
  ⟨a.structure_coherent,a.vanishing_coherent h,weak_coherent_hausdorff a⟩
end Oka.Grauert.Normalize
