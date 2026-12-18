module

public import Oka.ManifoldBaseRange
public import Oka.LocalBaseGeneric

/-! Flat coherent sheaves over complex manifolds. Joint base change is open, and equivalent to local constancy above the given degree. -/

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

theorem variation :
    (∀ i ≥ q, Function.Bijective (ManifoldBase.compare g M i p)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i > q, h g M i y = h g M i p := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.tail_constancy (lift g) M q (coefficients U n) p (charts U n)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d) hflat rfl
    (fun _ _ _ e => e)

theorem failure_analytic :
    AnalyticSubset (manifold (Fin n → ℂ) U)
      {y | ∃ i ≥ q, ¬ Function.Surjective (ManifoldBase.compare g M i y)} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.failure_analytic (lift g) M q (coefficients U n) (charts U n)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d) hflat rfl
    (Atlas.coherent (manifold_atlas U))

theorem open_locus :
    IsOpen {y | ∀ i ≥ q, Function.Bijective (ManifoldBase.compare g M i y)} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.open_tail (lift g) M q (coefficients U n) (charts U n)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d) hflat
end Oka.Grauert.ManifoldBase
