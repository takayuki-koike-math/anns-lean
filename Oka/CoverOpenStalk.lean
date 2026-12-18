module

public import Oka.CoverOpenMap

/-! The term isomorphism on germs and its behaviour on representatives and local scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (U : Opens Y) {Z Z' : Opens U}
variable (M Ω l) (x : U)

abbrev localSheaf (n : ℕ) :=
  Cech.sheaf (openLift u U).σ (localSource (f := f) M U) (pieces (pre f U) Ω) l n

def openTerm (n : ℕ) :
    G c (Cech.sheaf u.σ M Ω l n) x.val ≃ₗ[ℂ]
      G (subScalars U c) (localSheaf u M Ω l U n) x :=
  (StalkModule.fromOpen c _ U x).symm.trans
    (StalkModule.ofIso _ x (asIso (openMap u M Ω l n U)))

theorem openTerm_germ (n : ℕ) (h : x ∈ Z)
    (v : Sec (Cech.sheaf u.σ M Ω l n) (Open.up U Z)) :
    openTerm u M Ω l c U x n
        (ComplexStalk.germ c (Cech.sheaf u.σ M Ω l n) ((up_mem U x).mpr h) v) =
      ComplexStalk.germ (subScalars U c) (localSheaf u M Ω l U n) h
        (action (openMap u M Ω l n U) Z v) := by
  rw [openTerm,LinearEquiv.trans_apply,← StalkModule.fromOpen_germ c (Cech.sheaf u.σ M Ω l n) U x h v,
    LinearEquiv.symm_apply_apply]
  exact morph_germ (subScalars U c) (openMap u M Ω l n U) h v

theorem openTerm_act (n : ℕ) (z : stalk S x.val)
    (v : G c (Cech.sheaf u.σ M Ω l n) x.val) :
    openTerm u M Ω l c U x n (StalkModule.act z v) =
      StalkModule.act ((StalkRing.fromOpen S U x).symm z) (openTerm u M Ω l c U x n v) := by
  let F := StalkModule.fromOpen c (Cech.sheaf u.σ M Ω l n) U x
  have e : F.symm (StalkModule.act z v) =
      StalkModule.act ((StalkRing.fromOpen S U x).symm z) (F.symm v) := by
    apply F.injective
    rw [LinearEquiv.apply_symm_apply]
    unfold F
    rw [StalkModule.fromOpen_act,RingEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact (congrArg (StalkModule.ofIso _ x (asIso (openMap u M Ω l n U))) e).trans
    (StalkModule.ofIso_act _ _ _ _ _)
end Oka.Grauert.Perfect
