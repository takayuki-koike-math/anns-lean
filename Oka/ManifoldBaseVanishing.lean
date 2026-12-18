module

public import Oka.ManifoldBaseVariation

/-! Fibre vanishing above a degree implies nearby vanishing, upper semicontinuity in that degree, and base change throughout the tail. -/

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

theorem vanishing (t : ∀ i > q, h g M i p = 0) :
    Function.Bijective (ManifoldBase.compare g M q p) ∧
      ∀ᶠ y in 𝓝 p, h g M q y ≤ h g M q p ∧
        (∀ i > q, h g M i y = 0) ∧
        ∀ i ≥ q, Function.Bijective (ManifoldBase.compare g M i y) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  exact LocalBase.boundary (lift g) M q (coefficients U n) p (charts U n)
    (manifold_atlas D) (manifold_atlas U) (properSupport_of_proper hf M) hM (coefficients D d) hflat rfl t

theorem generic :
    ∃ Z : Set U, AnalyticSubset (manifold (Fin n → ℂ) U) Z ∧ Dense Zᶜ ∧
      ∀ y ∉ Z, ∃ (V : Opens U) (_ : y ∈ V) (m : ℕ) (r : ℕ → ℕ),
        (∀ i ≥ m, r i = 0) ∧
        (∀ i, ImageRank.TrivialOn (manifoldImage g i M) V (r i)) ∧
        ∀ z ∈ V, ∀ i, Function.Bijective (ManifoldBase.compare g M i z) ∧
          h g M i z = r i := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) U
  obtain ⟨Z,hZ,hd,w⟩ := LocalBase.generic (lift g) M (manifold_atlas D) (manifold_atlas U)
    (properSupport_of_proper hf M) hM (coefficients D d) hflat
  refine ⟨Z,hZ,hd,fun y hy => ?_⟩
  obtain ⟨V,hv,m,r,e,t,k⟩ := w y hy
  exact ⟨V,hv,m,r,e,t,fun z hz => k z hz (charts U n)⟩
end Oka.Grauert.ManifoldBase
