module

public import Oka.AnalyticSpaceStalk

/-! Closed immersions and their cancellation property in the category of analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

/-- Closed embedding on points and surjectivity on local rings. -/
structure ClosedImmersion (f : X ⟶ Y) : Prop where
  closed : Topology.IsClosedEmbedding f.base
  onto : ∀ x, Function.Surjective (f.stalkMap x)

variable {f : X ⟶ Y}

theorem mono_of_injective (i : Function.Injective f.base)
    (o : ∀ x, Function.Surjective (f.stalkMap x)) : Mono f := by
  constructor
  intro W r s h
  have t : ∀ w : W, r.base w = s.base w := fun w => i (base_apply h w)
  apply ext_at t
  intro w
  apply RingHom.ext
  intro a
  obtain ⟨b,rfl⟩ := o (s.base w) a
  have k : (r ≫ f).base w = f.base (s.base w) := base_apply h w
  exact (at_comp r f w (t w) rfl k b).symm.trans
    ((DFunLike.congr_fun (at_equal h w k rfl) b).trans (comp_stalk s f w b))

theorem ClosedImmersion.mono (h : ClosedImmersion f) : Mono f :=
  mono_of_injective h.closed.injective h.onto

theorem ClosedImmersion.proper (h : ClosedImmersion f) : IsProperMap f.base :=
  h.closed.isProperMap

theorem ClosedImmersion.comp {g : Y ⟶ Z} (h : ClosedImmersion f) (k : ClosedImmersion g) :
    ClosedImmersion (f ≫ g) where
  closed := k.closed.comp h.closed
  onto x := by
    intro u
    obtain ⟨s,hs⟩ := h.onto x u
    obtain ⟨t,ht⟩ := k.onto (f.base x) s
    exact ⟨t,(comp_stalk f g x t).trans ((congrArg (f.stalkMap x) ht).trans hs)⟩
end Oka.Grauert.AnalyticSpace
