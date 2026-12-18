module

public import Oka.CohomologyPullUnique

/-! The off-diagonal component in a cochain horseshoe induces maps of syzygies. Each step reverses the sign on the quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)

def lift (q : ℕ) : syz J q ⟶ syz I (q+1) :=
  kernel.lift _ (inc J q ≫ T.t q) (by
    have a := T.square q
    unfold Horseshoe.Step at a
    rw [assoc,← neg_eq_iff_eq_neg.mpr a,Preadditive.comp_neg,← assoc]
    change -((inc J q ≫ d J q) ≫ _) = _
    rw [inc_d,zero_comp,neg_zero])

theorem lift_inc (q : ℕ) :
    lift T q ≫ inc I (q+1) = inc J q ≫ T.t q :=
  kernel.lift_ι _ _ _

theorem proj_lift (q : ℕ) :
    proj J q ≫ (-lift T (q+1)) = T.t q ≫ proj I (q+1) := by
  rw [← cancel_mono (inc I (q+1+1)),assoc,assoc,Preadditive.neg_comp,lift_inc,proj_inc,
    Preadditive.comp_neg,← assoc,proj_inc]
  exact neg_eq_iff_eq_neg.mpr (T.square q)

def chain (q : ℕ) : row J q ⟶ row I (q+1) :=
  ShortComplex.homMk (lift T q) (T.t q) (-(lift T (q+1))) (lift_inc T q) (proj_lift T q).symm

theorem aug_lift : C.g ≫ (-lift T 0) = T.a ≫ proj I 0 := by
  rw [← cancel_mono (inc I 1),assoc,assoc,Preadditive.neg_comp,lift_inc,proj_inc,Preadditive.comp_neg]
  exact neg_eq_iff_eq_neg.mpr T.bottom

def start : C ⟶ row I 0 :=
  ShortComplex.homMk (𝟙 _) T.a (-(lift T 0)) (by rw [id_comp]; exact T.left.symm) (aug_lift T).symm
end Oka.Grauert.LerayBoundary
