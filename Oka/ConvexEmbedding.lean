module

public import Oka.ConvexManifold

/-! The classical two Stein conditions give a closed holomorphic embedding and entire extension on a complex manifold. -/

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
variable (D : Opens X) [T2Space D] [SecondCountableTopology D]

theorem embedding (hc : HolomorphicallyConvex (Fin d → ℂ) D) (hs : HolomorphicSeparation d D) :
    ∃ f : X → (Fin (6*d+3) → ℂ),
      ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin (6*d+3) → ℂ) ∞ f D ∧
      Topology.IsClosedEmbedding (fun x : D => f x) ∧
      (∀ z, Second.AnalyticSetAt (f '' (D : Set X)) z) ∧
      ∀ g : X → ℂ, ContMDiffOn 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ) ∞ g D →
        ∃ u : (Fin (6*d+3) → ℂ) → ℂ, AnalyticOnNhd ℂ u univ ∧ EqOn (u ∘ f) g D := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  obtain ⟨s,hc,_,ha,hl⟩ := ((criterion D).mpr ⟨hc,hs⟩).closed_embedding (dimension D)
  obtain ⟨f,hf,he⟩ := holomorphic_tuple s
  have eq : (fun x : D => f x) = (manifold (Fin d → ℂ) D).tuple s := funext he
  refine ⟨f,hf,by rwa [eq],?_,?_⟩
  · rw [← eq] at ha
    have heq : range (fun x : D => f x) = f '' (D : Set X) := by
      ext z
      exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩,
        by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩
    rwa [heq] at ha
  · intro g hg
    obtain ⟨u,hu,he'⟩ := hl (sectionOfFunction D ⊤ g (by rw [ambientOpen_top]; exact hg))
    exact ⟨u,hu,fun x hx => (congrArg u (he ⟨x,hx⟩)).trans (he' ⟨x,hx⟩)⟩


theorem cohomology :
    HolomorphicallyConvex (Fin d → ℂ) D ∧ HolomorphicSeparation d D ↔
      ∀ M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D),
        Coherent (structureSheaf (E := Fin d → ℂ) D) M → Vanishes M 1 := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact (criterion D).symm.trans (first_iff (manifold_atlas D))

theorem cartan (hc : HolomorphicallyConvex (Fin d → ℂ) D) (hs : HolomorphicSeparation d D)
    {M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}
    (hM : Coherent (structureSheaf (E := Fin d → ℂ) D) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Vanishes M q := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  have h := (criterion D).mpr ⟨hc,hs⟩
  exact h.cartan_via_embedding ((dimension D).global h) (M := M) hM

end Manifold
end Oka.Grauert.Convexity
