module

public import Oka.NormalizePresentation

/-! Extract total local representatives from an analytic atlas. -/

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

theorem model_of_presentation [FiniteDimensional ℂ V] {j : U → V}
    (hp : p ∈ U) (h : Presentation (onOpen A U) j) :
    ∃ (u : X → V) (v : V → X), Model A (range j) u v p := by
  have : Nonempty U := ⟨⟨p,hp⟩⟩
  obtain ⟨k,hk⟩ := Function.injective_iff_hasLeftInverse.mp h.embedding.injective
  let u := Function.extend (Subtype.val : U → X) j (fun _ => 0)
  have e : ∀ y : U, u y = j y := Subtype.val_injective.extend_apply j _
  exact ⟨u,Subtype.val ∘ k,Filter.Eventually.mono (U.isOpen.mem_nhds hp) fun x hx =>
    param_of_open (param_of_presentation h hk ⟨x,hx⟩) e⟩

/-- Every point of an abstract reduced space admits a model, in finite but
not necessarily globally bounded dimension. -/
theorem exists_model (a : Atlas A) (p : X) :
    ∃ (d : ℕ) (Z : Set (Fin d → ℂ)) (u : X → (Fin d → ℂ)) (v : (Fin d → ℂ) → X),
      Model A Z u v p := by
  have b : LocalEmbeddings A := SteinFactor.embeddings_of_cover (fun x => by
    obtain ⟨U,_,h,H⟩ := a x ⊤ trivial
    exact ⟨U,h,H⟩)
  obtain ⟨U,hp,d,j,hj⟩ := b p
  exact ⟨d,range j,model_of_presentation hp hj⟩
end Oka.Grauert.Normalize
