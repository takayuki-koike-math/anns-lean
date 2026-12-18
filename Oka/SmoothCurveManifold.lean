module

public import Oka.SmoothCurveFailure
public import Oka.VariationStructure
public import Oka.ManifoldBaseVanishing

/-! Curves without a global coordinate. Single-degree base change, constant rank, and semicontinuity for ordinary proper holomorphic maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D] [SecondCountableTopology U]
variable (q : ℕ) (p : U) (hf : IsProperMap f) (hM : Coherent _ M)
variable (hn : n = 1) (k : ∀ x, FlatAt g M x)
include hf hM hn k

theorem manifold_beta :
    Function.Bijective (ManifoldBase.compare g M q p) ↔
      ∃ j, LocalRank.FreeNear (manifoldImage g (q+1) M) p j := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact beta_iff (lift g) M q (coefficients U n) p (charts U n)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM
    (coefficients D d) k (fun y => (Coordinate.parameter_count_fin U y).trans hn)

theorem manifold_constant (j : ℕ) :
    (∀ᶠ y in 𝓝 p, h g M q y = j) ↔
      LocalRank.FreeNear (manifoldImage g q M) p j ∧
      ∃ r, LocalRank.FreeNear (manifoldImage g (q+1) M) p r := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact constant_iff (lift g) M q p (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM
    (charts U n) (coefficients D d) k (fun y => (Coordinate.parameter_count_fin U y).trans hn) j

theorem manifold_jump (j : ℕ) :
    AnalyticSubset (manifold (Fin n → ℂ) U) {y | j ≤ h g M q y} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact jump (lift g) M q (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM
    (charts U n) (coefficients D d) k (fun y => (Coordinate.parameter_count_fin U y).trans hn) j

theorem manifold_upper : UpperSemicontinuous (h g M q) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact semicontinuity (lift g) M q (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM
    (charts U n) (coefficients D d) k (fun y => (Coordinate.parameter_count_fin U y).trans hn)

theorem manifold_discrete :
    _root_.IsDiscrete {y | ∃ i ≥ q, ¬ Function.Bijective (ManifoldBase.compare g M i y)} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact tail_discrete (lift g) M q (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM
    (charts U n) (coefficients D d) k (fun y => (Coordinate.parameter_count_fin U y).trans hn)
end Oka.Grauert.SmoothCurve
