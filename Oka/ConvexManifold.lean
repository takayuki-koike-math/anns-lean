module

public import Oka.ConvexThickening
public import Oka.ManifoldAtlas

/-! For complex manifolds the chart dimension bounds the local embedding dimension. No global coordinates are assumed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Manifold
variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable (D : Opens X)

theorem dimension : EmbeddingDimensionLE (manifold (Fin d → ℂ) D) d := by
  intro p
  let e := chartAt (Fin d → ℂ) p.val
  let U : Opens D := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  have hp : p ∈ U := mem_chart_source _ _
  have hm : ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ) ∞ e e.source := contMDiffOn_chart
  let s : Fin d → Coeff (manifold (Fin d → ℂ) D).R U :=
    fun i => sectionOfFunction D U (fun x => e x i) ((contMDiffOn_pi_module_iff.mp hm i).mono
      (by rintro _ ⟨y,hy,rfl⟩; exact hy))
  refine ⟨U,hp,s,?_⟩
  intro W hw t
  let g := functionOfSection D W (E := Fin d → ℂ) t
  have h := holNear_section D W t p.val ⟨p,hw,rfl⟩
  refine ⟨g ∘ e.symm,in_coordinates (show p.val ∈ e.source from hp) h,
    Eventually.of_forall fun y hy hz => ?_⟩
  change _ = g (e.symm (e y.val))
  rw [e.left_inv (show y.val ∈ e.source from hy)]
  exact (functionOfSection_value D W (E := Fin d → ℂ) t ⟨y,hz⟩).symm

def HolomorphicSeparation (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (D : Opens X) :=
  ∀ x y : D, x ≠ y → ∃ f : X → ℂ, ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ) ∞ f D ∧ f x ≠ f y

omit [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] in
theorem separation :
    Separates (manifold (Fin d → ℂ) D) ↔ HolomorphicSeparation d D := by
  constructor
  · intro h x y e
    obtain ⟨s,hs⟩ := h x y e
    let f := functionOfSection D ⊤ (E := Fin d → ℂ) s
    have he (x : D) : f x = (manifold (Fin d → ℂ) D).val s x :=
      functionOfSection_value D ⊤ s ⟨x,trivial⟩
    refine ⟨f,?_,by rw [he,he]; exact hs⟩
    simpa only [ambientOpen_top] using functionOfSection_holomorphic D ⊤ (E := Fin d → ℂ) s
  · intro h x y e
    obtain ⟨f,hf,hs⟩ := h x y e
    exact ⟨sectionOfFunction D ⊤ f (by rw [ambientOpen_top]; exact hf),hs⟩

variable [T2Space D] [SecondCountableTopology D]

theorem criterion :
    IsStein (manifold (Fin d → ℂ) D) ↔
      HolomorphicallyConvex (Fin d → ℂ) D ∧ HolomorphicSeparation d D := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  rw [stein_iff (manifold_atlas D),separation]
  simp only [Convex,hull_eq,HolomorphicallyConvex]

end Manifold
end Oka.Grauert.Convexity
