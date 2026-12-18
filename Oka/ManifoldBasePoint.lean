module

public import Oka.ManifoldBaseData

/-! The comparison theorem for a proper holomorphic map. Only the given fibre needs to be flat over the base. -/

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
variable (hflat : FlatFibre g M p)
include hf hM hflat

theorem base_change (e : Function.Surjective (ManifoldBase.compare g M q p)) :
    Function.Bijective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.base_change (lift g) M q (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat e

theorem free_iff (e : Function.Surjective (ManifoldBase.compare g M (q+1) p)) :
    (∃ r, LocalRank.FreeNear (manifoldImage g (q+1) M) p r) ↔
      Function.Surjective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.locally_free_iff (lift g) M q (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat e

theorem free_rank (e : Function.Surjective (ManifoldBase.compare g M q p))
    (t : ∀ i, q = i+1 → Function.Surjective (ManifoldBase.compare g M i p)) :
    LocalRank.FreeNear (manifoldImage g q M) p (h g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.rank (lift g) M q (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat rfl e t
end Oka.Grauert.ManifoldBase
