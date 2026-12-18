module

public import Oka.NormalizeRealize

/-! Arbitrary finite-dimensional germ models give an atlas in standard finite coordinates. -/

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
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

theorem presentation_linear (h : Presentation A u) (e : V ≃L[ℂ] (I → ℂ)) :
    Presentation A (e ∘ u) where
  embedding := e.toHomeomorph.isEmbedding.comp h.embedding
  analytic x := by
    rw [← Set.image_univ]
    exact h.image e ⊤ x trivial
  pull U f hf := h.pull U (f ∘ e) (fun x hx => (hf x hx).comp_of_eq (e.analyticAt (u x)) rfl)
  localRep x U hx a := by
    obtain ⟨g,hg,t⟩ := h.localRep x U hx a
    refine ⟨g ∘ e.symm,hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _),?_⟩
    simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using t

def EmbeddedAt (A : Functions X) (p : X) : Prop :=
  ∃ (U : Opens X) (_ : p ∈ U) (d : ℕ) (j : U → (Fin d → ℂ)), Presentation (onOpen A U) j

theorem Model.embedded [FiniteDimensional ℂ V] (m : Model A Z u v p) : EmbeddedAt A p := by
  obtain ⟨U,hp,h⟩ := m.presentation
  exact ⟨U,hp,_,_,presentation_linear h (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv⟩

theorem atlas_iff [LocallyCompactSpace X] : Atlas A ↔ ∀ x, EmbeddedAt A x :=
  SteinFactor.atlas_iff_embeddings
end Oka.Grauert.Normalize
