module

public import Oka.RingedBackTest

/-! The adjunction unit has the extension and uniqueness properties on all stalks at once. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x))

variable (L : ∀ x, testAt σ c E M x)

def realize : PointFamily.linearAt d ((back σ).obj M) E x :=
  PointFamily.atStalk d E x (adjoint σ (test σ c E L))

theorem realize_unit (z : G c M (f x)) :
    realize σ c d x E L (stalkMap σ c d x (unit σ M) z) = L x z := by
  obtain ⟨U,_,h,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [on_germ]
  unfold realize
  rw [PointFamily.atStalk_germ]
  let eval := fun w : M ⟶ push σ (PointFamily.sheaf E) =>
    PointFamily.sections E (pre f U)
      (upstairs σ _ U (action w U s)) ⟨x,h⟩
  exact (congrArg eval (triangle σ (test σ c E L))).trans (test_germ σ c x E L h s)

theorem unit_ext (a b : ∀ x, PointFamily.linearAt d ((back σ).obj M) E x)
    (e : ∀ x, ∀ z : G c M (f x),
      a x (stalkMap σ c d x (unit σ M) z) = b x (stalkMap σ c d x (unit σ M) z))
    (y : G d ((back σ).obj M) x) : a x y = b x y := by
  have t : PointFamily.assign d E a = PointFamily.assign d E b := by
    apply unique σ
    ext U s
    funext y
    have h : f y.val ∈ U.unop := y.property
    have j := e y.val (germ c M h s)
    rw [on_germ] at j
    exact j
  exact (PointFamily.assign_apply d E a x y).symm.trans
    ((congrArg (fun w => PointFamily.atStalk d E x w y) t).trans
      (PointFamily.assign_apply d E b x y))
end Oka.Grauert.Ringed
