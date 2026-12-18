module

public import Oka.ManifoldBasePoint

/-! In dimension n, local freeness in the next n degrees suffices. A finite number of infinitesimal tests detect all comparisons in each tail. -/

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

theorem in_range (t : ∀ i, q < i → i ≤ q + n →
    ∃ r, LocalRank.FreeNear (manifoldImage g i M) p r) :
    Function.Bijective (ManifoldBase.compare g M q p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  refine LocalBase.of_free (lift g) M q (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat ?_
  intro i hi lt
  rw [show ((charts U n).equations p).list.length = n from parameter_count_fin U p] at lt
  exact t i hi lt

theorem finite_test :
    ∃ m N : ℕ, ∀ j ≥ N, ∀ i, p ∉ bad g M i ↔ ∀ l, i ≤ l → l < m →
      Function.Surjective (reduction g M l p j) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.finite_window (lift g) M (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat

theorem tail :
    p ∉ bad g M q ↔ ∀ i ≥ q, Function.Bijective (ManifoldBase.compare g M i p) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.tail (lift g) M q (coefficients U n) p ((charts U n).equations p)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d)
    ((charts U n).only p) ((charts U n).regular p) hflat
end Oka.Grauert.ManifoldBase
