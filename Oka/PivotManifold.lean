module

public import Oka.PivotEuler
public import Oka.DegreeManifold

/-! Base change is equivalent to local constancy of a partial Euler characteristic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ManifoldBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))
variable [T2Space X] [T2Space Y] [SecondCountableTopology D] [SecondCountableTopology U]
variable (q : ℕ) (p : U) (hf : IsProperMap f) (hM : Coherent _ M)
variable (hflat : ∀ x, FlatAt g M x)
include hf hM hflat

theorem base_iff_partial :
    Function.Surjective (ManifoldBase.compare g M q p) ↔
      ∀ᶠ y in 𝓝 p, Perfect.partialEuler (h g M) q y = Perfect.partialEuler (h g M) q p := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.base_iff_partial (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) q p

theorem base_of_minimum
    (m : ∀ᶠ y in 𝓝 p, Perfect.partialEuler (h g M) q p ≤ Perfect.partialEuler (h g M) q y) :
    Function.Bijective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  have t := Perfect.base_of_partial_minimum (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) q p m
  exact base_change g M q p hf hM (fun x _ => hflat x) t
end Oka.Grauert.ManifoldBase
