module

public import Oka.CoverOpenFamily
public import Oka.ManifoldBaseVariation

/-! Cohomology of actual fibres for proper holomorphic maps of complex manifolds in arbitrary base dimension. -/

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

theorem calculates : Perfect.Calculates (unthick (manifold (Fin n → ℂ) U))
    (coefficients U n) (h g M) p := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.calculate (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat p

theorem matrices : Perfect.MatricesAt (manifold (Fin n → ℂ) U) (h g M q) p := by
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact (calculates g M p hf hM hflat).matrices (Atlas.coherent (manifold_atlas U)) q

theorem upper : UpperSemicontinuous (h g M q) :=
  Perfect.upper (fun y => matrices g M q y hf hM hflat)

theorem jump (j : ℕ) :
    AnalyticSubset (manifold (Fin n → ℂ) U) {y | j ≤ h g M q y} :=
  Perfect.jump (fun y => matrices g M q y hf hM hflat) j
end Oka.Grauert.ManifoldBase
