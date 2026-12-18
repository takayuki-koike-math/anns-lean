module

public import Oka.HolomorphicDirect

/-! Holomorphic maps on the full open manifold from maps in ambient notation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace F Y]


abbrev allOpen (X : Type) [TopologicalSpace X] : Opens X := ⊤

def fromAmbient {u : X → Y} (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ u) :
    Map (manifold E (allOpen X)) (manifold F (allOpen Y))
      (TopCat.ofHom (X := ↥(allOpen X)) (Y := ↥(allOpen Y))
        ⟨fun x => ⟨u x.val,trivial⟩,(hu.continuous.comp continuous_subtypeVal).subtype_mk _⟩) := by
  apply Map.ofPull
  intro D s
  let A := allOpen X
  let B := allOpen Y
  let W : Opens A := ⟨{x | (⟨u x.val,trivial⟩ : B) ∈ D},D.isOpen.preimage
    ((hu.continuous.comp continuous_subtypeVal).subtype_mk _)⟩
  let w := functionOfSection B D (E := F) s
  have hw : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w ∘ u) (ambientOpen A W) := by
    rintro _ ⟨x,hx,rfl⟩
    have ht : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ w (u x.val) :=
      (functionOfSection_holomorphic B D s).contMDiffAt
        ((ambientOpen B D).isOpen.mem_nhds ⟨⟨u x.val,trivial⟩,hx,rfl⟩)
    exact (ht.comp x.val (hu x.val)).contMDiffWithinAt
  refine ⟨sectionOfFunction A W (w ∘ u) hw,?_⟩
  intro x
  exact functionOfSection_value B D (E := F) s ⟨⟨u x.val.val,trivial⟩,x.property⟩

end Oka.Grauert.ProjectiveFamily
