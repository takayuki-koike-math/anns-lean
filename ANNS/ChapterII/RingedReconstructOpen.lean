module

public import ANNS.ChapterII.RingedReconstructTransitions

/-! # II.3.97. A smooth open chart induces an open immersion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SmoothChart
variable {Z : TopCat.{0}} [ChartedSpace E Z] {V : Opens E}

theorem on_open (T : Opens V) (t : (Functions.smooth 𝓘(ℝ,E) (TopCat.of V)).ring T) : ∃ g : E → ℂ,
    ∀ x : T, g x.val.val = t.val x ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g x.val.val := by
  classical
  let g := fun y : E ↦ if h : y ∈ V then
    if k : (⟨y,h⟩ : V) ∈ T then t.val ⟨⟨y,h⟩,k⟩ else 0 else 0
  have hg (x : T) : g x.val.val = t.val x := by simp [g,x.val.property,x.property]
  have hr : Represents (X := (Functions.smooth 𝓘(ℝ,E) (TopCat.of V)).object) T (fun y ↦ g y.val) :=
    ⟨t,fun x ↦ ((Functions.smooth 𝓘(ℝ,E) (TopCat.of V)).value_point x t).trans (hg x).symm⟩
  exact ⟨g,fun x ↦ ⟨hg x,contMDiffAt_subtype_iff (x := x.val) |>.mp
    ((represents_smooth (E := E) (Z := TopCat.of V)).mp hr x)⟩⟩

theorem immersion (f : euclid V ⟶ (Functions.smooth 𝓘(ℝ,E) Z).object)
    (h : IsOpenEmbedding (Functions.base f)) (e : Z → E)
    (he : ∀ y : V, e (Functions.base f y) = y.val)
    (hd : ∀ y : V, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (Functions.base f y)) :
    LocallyRingedSpace.IsOpenImmersion f.val := by
  refine ⟨h,?_⟩
  intro U
  let W : Opens Z := h.functor.obj U
  let T := (Opens.map (Functions.base f)).obj W
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t hst
    apply Subtype.ext
    funext x
    obtain ⟨x,y,hy,rfl⟩ := x
    let z : T := ⟨y,⟨y,hy,rfl⟩⟩
    exact (Functions.sharp_value f W s z).symm.trans
      ((congrArg (fun k : (Functions.smooth 𝓘(ℝ,E) (TopCat.of V)).ring T ↦ k.val z) hst).trans (Functions.sharp_value f W t z))
  · intro t
    obtain ⟨g,hg⟩ := on_open (V := V) T t
    have hr : Represents (X := (Functions.smooth 𝓘(ℝ,E) Z).object) W (g ∘ e) := by
      apply (represents_smooth (E := E) (Z := Z)).mpr
      rintro ⟨_,y,hy,rfl⟩
      apply ContMDiffAt.comp _ _ (hd y)
      rw [he]
      exact (hg ⟨y,⟨y,hy,rfl⟩⟩).2
    obtain ⟨s,hs⟩ := hr
    refine ⟨s,?_⟩
    apply Subtype.ext
    funext x
    exact (Functions.sharp_value f W s x).trans
      (((Functions.smooth 𝓘(ℝ,E) Z).value_point _ s).symm.trans ((hs _).trans
        ((congrArg g (he x.val)).trans (hg x).1)))

end SmoothChart

end LocRingSpC
end ANNS.ChapterII.Ringed
