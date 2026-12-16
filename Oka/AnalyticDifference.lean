module

public import Oka.SupportQuotientMap
public import Oka.FibreAnalytic

/-! The closure of a difference of analytic sets is the support of a coherent ideal on the larger set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


open SiteSections

theorem support_difference (A : Functions X) (h : E ⊆ Z) (he : IsClosed E) :
    moduleSupport (kernel (restrict A h)) = closure (Z \ E) := by
  let r := restrict A h
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    let U : Opens X := ⟨(closure (Z \ E))ᶜ,isClosed_closure.isOpen_compl⟩
    refine hx ⟨U,hn,?_⟩
    intro W i s
    apply kernelInclusion_injective r W
    rw [map_zero]
    apply values_zero
    intro y hy
    have hE : y.val ∈ E := by
      by_contra e
      exact i y.property (subset_closure ⟨hy,e⟩)
    rw [← restriction_value h y hE]
    exact (congrArg (value y hE) (kernelInclusion_condition r W s)).trans (value_zero _ _)
  · apply closure_minimal _ (support_closed _)
    rintro x ⟨hx,hn⟩ ⟨U,hu,zero⟩
    let W := U ⊓ (⟨Eᶜ,he.isOpen_compl⟩ : Opens X)
    let y : W := ⟨x,hu,hn⟩
    let t := action (quotientMap A Z) W (1 : Coeff A.R W)
    have ht : action r W t = 0 := values_zero _ fun z hz => (z.property.2 hz).elim
    obtain ⟨s,hs⟩ := exists_kernelSection r W t ht
    rw [zero (show W ≤ U from inf_le_left) s,map_zero] at hs
    have e : value y hx t = 0 := (congrArg (value y hx) hs.symm).trans (value_zero _ _)
    unfold t at e
    rw [value_map,map_one] at e
    exact one_ne_zero e

theorem analytic_difference [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (hz : AnalyticSubset A Z) (he : AnalyticSubset A E) :
    AnalyticSubset A (closure (Z \ E)) := by
  have h : E ∩ Z ⊆ Z := inter_subset_right
  rw [← Set.sdiff_inter_self_eq_sdiff,← support_difference A h (he.closed.inter hz.closed)]
  exact support_analytic a (kernel_coherent _ (quotient_coherent a hz)
    (quotient_coherent a (analytic_inter he hz)))
end Oka.Grauert.SupportedFibres
