module

public import Oka.EulerPrefix
public import Oka.CoverOpenManifold

/-! Closed-fibre Euler characteristics for proper holomorphic maps of complex manifolds. -/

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

abbrev chi := Perfect.euler (h g M)

theorem euler : IsLocallyConstant (chi g M) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.euler_family (lift g) (coefficients U n) (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) (properSupport_of_proper hf M) hM rfl (charts U n) hflat
    (Atlas.coherent (manifold_atlas U))

theorem euler_eq [PreconnectedSpace U] (x y : U) : chi g M x = chi g M y :=
  (euler g M hf hM hflat).apply_eq_of_preconnectedSpace x y

theorem euler_finite :
    ∃ m, ∀ᶠ y in 𝓝 p, (∀ i ≥ m, h g M i y = 0) ∧
      chi g M y = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h g M i y : ℤ) := by
  obtain ⟨m,w⟩ := (calculates g M p hf hM hflat).bound
  exact ⟨m,w.mono fun _ e => ⟨e,Perfect.euler_sum e⟩⟩

theorem partial_upper : UpperSemicontinuous (Perfect.partialEuler (h g M) q) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.partial_upper (fun y => calculates g M y hf hM hflat)
    (Atlas.coherent (manifold_atlas U)) (euler g M hf hM hflat) q

theorem partial_jump (j : ℤ) : AnalyticSubset (manifold (Fin n → ℂ) U)
    {y | j ≤ Perfect.partialEuler (h g M) q y} := by
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact Perfect.partial_jump (fun y => calculates g M y hf hM hflat)
    (Atlas.coherent (manifold_atlas U)) (euler g M hf hM hflat) q j
end Oka.Grauert.ManifoldBase
