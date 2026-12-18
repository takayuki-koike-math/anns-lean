module

public import Oka.ConstantFibreChange
public import Oka.PivotManifold

/-! Grauert's constant-dimension theorem at a point of a complex manifold, in arbitrary dimensions. -/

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

theorem constant_iff (r : ℕ) :
    (∀ᶠ y in 𝓝 p, h g M q y = r) ↔
      LocalRank.FreeNear (manifoldImage g q M) p r ∧
        Function.Bijective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.constant_iff_free (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) q p r

theorem constant_iff_adjacent :
    (∀ᶠ y in 𝓝 p, h g M (q+1) y = h g M (q+1) p) ↔
      Function.Surjective (ManifoldBase.compare g M (q+1) p) ∧
        Function.Surjective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.dimension_succ (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) q p

theorem constant_iff_zero :
    (∀ᶠ y in 𝓝 p, h g M 0 y = h g M 0 p) ↔
      Function.Surjective (ManifoldBase.compare g M 0 p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  have e := Perfect.dimension_iff (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U)) (fun _ => Function.injective_id) 0 p
  simp at e
  exact e

theorem constant_rank (e : IsLocallyConstant (h g M q)) :
    LocalRank.FreeNear (manifoldImage g q M) p (h g M q p) ∧
      Function.Bijective (ManifoldBase.compare g M q p) :=
  (constant_iff g M q p hf hM hflat _).mp ((IsLocallyConstant.iff_eventually_eq _).mp e p)
end Oka.Grauert.ManifoldBase
