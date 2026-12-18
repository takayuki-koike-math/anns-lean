module

public import Oka.NormalizeDensity

/-! Solving the equations away from the denominator zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x)
variable {d : V → ℂ} {F : I → V → ℂ} (y : pre (projection A) U)
variable (e : Equations A u G d F y.val.base)

omit [Fintype I]
include h y e in
theorem graph_near_range (a : Atlas A) :
    ∀ᶠ z in 𝓝 (chartMap A U u G y), z ∈ rationalGraph Z d F →
      z ∈ range (chartMap A U u G) := by
  have hy : y.val.base ∈ U := y.property
  have m := h ⟨_,hy⟩
  have r := m.right.and (m.back.eventually ((U.isOpen.eventually_mem hy).and e.2.2))
  have i : Tendsto Prod.fst (𝓝 (chartMap A U u G y)) (𝓝 (u y.val.base)) :=
    continuous_fst.tendsto _
  filter_upwards [i.eventually (eventually_nhdsWithin_iff.mp r)] with z hz he
  obtain ⟨hr,hu,_,hq⟩ := hz he.1.1
  have hw : (lift a (v z.1)).base = v z.1 := base_lift a _
  have hw' : (lift a (v z.1)).base ∈ U := hw.symm ▸ hu
  refine ⟨⟨lift a (v z.1),hw'⟩,Prod.ext ?_ ?_⟩
  · exact (congrArg u hw).trans hr
  · funext k
    apply mul_left_cancel₀ he.2
    have hq' := hq _ hw k
    rw [hr] at hq'
    exact hq'.symm.trans (he.1.2 k)
end Oka.Grauert.Normalize
