module

public import Oka.NormalizeMap

/-! Preservation of regularity over the original regular locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}

theorem param_regular (a : Atlas A) (h : w.base ∈ reg A) (m : Param A Z u v w.base) :
    Param (functions A) Z (u ∘ Branch.base) (lift a ∘ v) w := by
  have k : Tendsto (lift a) (𝓝 w.base) (𝓝 w) := by
    have e := (continuous_lift a h).tendsto
    rwa [regular_unique a h] at e
  refine ⟨m.mem,m.analytic,m.cont.comp (continuous_base A).continuousAt,k.comp m.back,?_,?_,?_⟩
  · exact (congrArg (lift a) m.left).trans (regular_unique a h)
  · simp only [Function.comp_apply,base_lift]
    exact m.right
  intro b
  constructor
  · intro t
    obtain ⟨g,hg,e⟩ := (m.represent _).mp (hol_lift a t h)
    refine ⟨g,hg,?_⟩
    filter_upwards [((continuous_base A).tendsto w).eventually e,regular_near a h] with y hy he
    exact (congrArg b he).symm.trans hy
  rintro ⟨g,hg,e⟩
  exact (hol_base (w := w) (m.pull hg)).congr e.symm

theorem model_regular (a : Atlas A) (h : w.base ∈ reg A) (m : Model A Z u v w.base) :
    Model (functions A) Z (u ∘ Branch.base) (lift a ∘ v) w := by
  filter_upwards [((continuous_base A).tendsto w).eventually
    (m.and ((open_reg A).eventually_mem h))] with z hz
  exact param_regular a hz.2 hz.1

theorem lift_regular (a : Atlas A) (h : w.base ∈ reg A) : w ∈ reg (functions A) := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a w.base
  exact (model_regular a h m).reg_iff.mpr (m.reg_iff.mp h)

theorem dense_regular_upstairs (a : Atlas A) : Dense (reg (functions A)) :=
  (dense_lifts a).mono fun _ => lift_regular a
end Oka.Grauert.Normalize
