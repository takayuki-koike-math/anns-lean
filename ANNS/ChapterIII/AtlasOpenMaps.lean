module

public import ANNS.ChapterIII.AtlasMorphism

/-! # ANNS III.2.1–3. Open embeddings with holomorphic local inverse on function sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Topology

def Reflects (A : Atlas X) (B : Atlas Y) (F : X → Y) : Prop :=
  ∀ (x : X) (g : Y → ℂ), A.Good (g ∘ F) x → B.Good g (F x)

theorem reflects_of_inverse (h : IsOpenEmbedding F)
    (hi : ∀ x, ∃ g : Y → X, B.RegularAt A g (F x) ∧ Function.LeftInverse g F) :
    A.Reflects B F := by
  intro x u hu
  obtain ⟨g,hh,he⟩ := hi x
  have hg : A.Good (u ∘ F) (g (F x)) := (he x).symm ▸ hu
  apply (hg.comp hh).congr
  filter_upwards [h.isOpen_range.mem_nhds (mem_range_self x)] with y hy
  obtain ⟨z,rfl⟩ := hy
  exact congrArg (u ∘ F) (he z)

theorem immersion (hf : A.Regular B F) (h : IsOpenEmbedding F) (hr : A.Reflects B F) :
    LocallyRingedSpace.IsOpenImmersion (morphism hf).val := by
  refine ⟨h,?_⟩
  intro U
  have hh : IsOpenEmbedding (Functions.base (morphism hf)) := h
  let W : Opens Y := hh.functor.obj U
  let T : Opens X := (Opens.map (Functions.base (morphism hf))).obj W
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t hst
    apply Subtype.ext
    funext x
    obtain ⟨x,y,hy,rfl⟩ := x
    let z : T := ⟨y,⟨y,hy,rfl⟩⟩
    exact congrArg (fun k : A.Ring T ↦ k.val z) hst
  · intro t
    let u : Y → ℂ := Function.extend F (extend (A := A) (W := T) t) 0
    have he (x : X) : u (F x) = extend (A := A) (W := T) t x :=
      h.injective.extend_apply _ _ _
    have hu : ∀ y ∈ W, B.Good u y := by
      rintro _ ⟨x,hx,rfl⟩
      apply hr x u
      have hx' : x ∈ T := ⟨x,hx,rfl⟩
      exact (extend_good (A := A) t hx').congr (Eventually.of_forall fun z ↦ (he z).symm)
    refine ⟨ofGood B W u hu,?_⟩
    apply Subtype.ext
    funext x
    exact (he x.val).trans (extend_eq (A := A) t x)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
