module

public import Oka.AnalyticGermRing
public import Oka.RegularHom
public import Oka.GeneralGrauert

/-! Pullback of reduced germs and constants along a holomorphic map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {x : X} {y : Y} {U V W : Opens X}
variable {f g : X → ℂ} {r s : stalk A.R x}
variable {j : TopCat.of X ⟶ TopCat.of Y} {I J : Type}

/-- Pullback on stalks for maps between reduced spaces. -/
abbrev onStalk (u : Map A B j) (x : X) :
    baseStalk B (j x) →+* baseStalk A x :=
  RegularSequence.pullAt (liftReduced u) x

theorem onStalk_germ (u : Map A B j) {D : Opens Y} (h : j x ∈ D) (a : Coeff B.R D) :
    onStalk u x (germ B.R h a) =
      germ A.R (show x ∈ pre j D from h) (Transfer.pull u.ringMap D a) :=
  RegularSequence.pullAt_germ (liftReduced u) x h a

theorem Rep.pull (u : Map A B j) {r : stalk B.R (j x)} {g : Y → ℂ}
    (h : Rep B r g) : Rep A (onStalk u x r) (fun z => g (j z)) := by
  obtain ⟨D,hx,a,rfl,t⟩ := h
  exact ⟨pre j D,hx,Transfer.pull u.ringMap D a,(onStalk_germ u hx a).symm,
    fun z => (u.ev a z).trans (t _)⟩

theorem onStalk_scalar (u : Map A B j) (a : Atlas A) (b : Atlas B) (x : X) (z : ℂ) :
    onStalk u x (scalar b (j x) z) = scalar a x z :=
  ((rep_const b z).pull u).unique (rep_const a z)

theorem onStalk_ext {k : TopCat.of X ⟶ TopCat.of Y} (u : Map A B j) (v : Map A B k)
    (t : ∀ᶠ z in 𝓝 x, j z = k z) {r : stalk B.R (j x)} {s : stalk B.R (k x)}
    {g : Y → ℂ} (h : Rep B r g) (l : Rep B s g) : onStalk u x r = onStalk v x s :=
  ((h.pull u).congr (t.mono fun _ e => congrArg g e)).unique (l.pull v)
end Oka.Grauert.AnalyticGerm
