module

public import Oka.NormalizeSeparated

/-! The canonical homeomorphism on the regular locus. -/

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

/-- Over the regular locus there is a single sheet. -/
def regularEquiv (a : Atlas A) :
    (Branch.base (A := A) ⁻¹' reg A) ≃ₜ reg A where
  toFun w := ⟨w.val.base,w.property⟩
  invFun x := ⟨lift a x.val,show (lift a x.val).base ∈ reg A by
    rw [base_lift]; exact x.property⟩
  left_inv w := Subtype.ext (w.val.unique_regular (base_lift a w.val.base).symm w.property).symm
  right_inv x := Subtype.ext (base_lift a x.val)
  continuous_toFun := ((continuous_base A).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (lift a) (reg A) from
        fun _ h => (continuous_lift a h).continuousWithinAt)

theorem regular_unique (a : Atlas A) (e : w.base ∈ reg A) : lift a w.base = w :=
  (w.unique_regular (base_lift a w.base).symm e).symm

theorem regular_near (a : Atlas A) (e : w.base ∈ reg A) :
    ∀ᶠ z in 𝓝 w, lift a z.base = z :=
  ((continuous_base A).continuousAt.eventually ((open_reg A).eventually_mem e)).mono
    fun _ hz => regular_unique a hz
end Oka.Grauert.Normalize
