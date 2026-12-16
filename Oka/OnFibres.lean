module

public import Oka.FiniteOn

/-! Analytic image, finite generation and uniform equations with local representatives of the map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Set B}
open Second
namespace FiniteOn
variable (h : FiniteOn π Z D)

variable {p : B}
include h

theorem closed (hp : p ∈ D) {F : V → Prop} (hf : ∀ z ∈ Points π Z p, ∀ᶠ w in 𝓝 z, F w) :
    ∀ᶠ x in 𝓝 p, ∀ z ∈ Points π Z x, F z := by
  obtain ⟨g,hg,hm⟩ := h.model hp
  apply (hm.closed (F := F) (fun z hz => hf z ⟨hz.1,(hg hz.1).symm.trans hz.2⟩)).mono
  exact fun x hx z hz => hx z ⟨hz.1,(hg hz.1).trans hz.2⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem image (hp : p ∈ D) : AnalyticSetAt (π '' Z) p := by
  obtain ⟨g,hg,hm⟩ := h.model hp
  rw [← hg.image_eq]
  exact hm.image

theorem relations (hp : p ∈ D) {I : Type} [Fintype I] (f : I → V → ℂ)
    (hf : ∀ z ∈ Points π Z p, ∀ i, Regular Z (f i) z) :
    Restricts p (Along π Z (LinearTest f)) := by
  obtain ⟨g,hg,hm⟩ := h.model hp
  apply (hm.relations f (fun z hz => hf z ⟨hz.1,(hg hz.1).symm.trans hz.2⟩)).congr
  exact fun _ _ => ⟨fun he z hz hπ => he z hz ((hg hz).trans hπ),
    fun he z hz hπ => he z hz ((hg hz).symm.trans hπ)⟩

theorem sections (hp : p ∈ D) :
    ∃ (I : Type) (_ : Fintype I) (G : I → V → ℂ),
      (∀ z ∈ Points π Z p, ∀ i, AnalyticAt ℂ (G i) z) ∧ GeneratesAt π Z p G := by
  obtain ⟨g,hg,hm⟩ := h.model hp
  obtain ⟨I,fi,G,hG,hgen⟩ := hm.sections
  refine ⟨I,fi,G,fun z hz => hG z ⟨hz.1,(hg hz.1).trans hz.2⟩,?_⟩
  filter_upwards [hgen] with q hq f hf
  obtain ⟨c,hc,he⟩ := hq f (fun z hz => hf z ⟨hz.1,(hg hz.1).symm.trans hz.2⟩)
  refine ⟨c,hc,?_⟩
  intro z hz
  filter_upwards [he z ⟨hz.1,(hg hz.1).trans hz.2⟩] with w hw hwz
  rw [← hg hwz]
  exact hw hwz

end FiniteOn

end Oka.FiniteMap
