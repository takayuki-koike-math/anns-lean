module

public import Oka.RegularFibre
public import Oka.LocalTopChange

/-! Pullback of a base germ commutes with restricting the lifted map to an open neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {V W : Opens Y} (U : Opens Y)

variable (x : pre f U)

theorem pull_restrict (z : stalk (Open.ring U S) (part f U x)) :
    StalkRing.fromOpen R (pre f U) x (pullAt (openLift u U) x z) =
      pullAt u x.val (StalkRing.fromOpen S U (part f U x) z) := by
  obtain ⟨V,_,hv,t,rfl⟩ := StalkRing.repr z
    (show part f U x ∈ (⊤ : Opens U) from trivial)
  rw [pullAt_germ,StalkRing.fromOpen_germ,StalkRing.fromOpen_germ]
  have h : f x.val ∈ up U V := (up_mem U (part f U x)).mpr hv
  refine Eq.trans ?_ (pullAt_germ u x.val h t).symm
  exact StalkRing.restrict R (eq_pre U f V).le
    ((up_mem (pre f U) x).mpr (show x ∈ pre (part f U) V from hv)) (pull u.σ (up U V) t)

theorem action_restrict (d : ℂ →+* Coeff R ⊤)
    (z : stalk (Open.ring U S) (part f U x))
    (v : G (subScalars (pre f U) d) (localSource (f := f) M U) x) :
    StalkModule.fromOpen d M (pre f U) x (act (pullAt (openLift u U) x z) v) =
      act (pullAt u x.val (StalkRing.fromOpen S U (part f U x) z))
        (StalkModule.fromOpen d M (pre f U) x v) := by
  rw [StalkModule.fromOpen_act,pull_restrict]
end Oka.Grauert.LocalBase
