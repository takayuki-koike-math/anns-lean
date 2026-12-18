module

public import Oka.GenericCohomologyExceptional

/-! Every analytic base change landing outside the exceptional set commutes with higher direct images, simultaneously in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem adic_beta (t : y ∉ exceptional f M) (q : ℕ) :
    Function.Bijective (FlatFamily.beta f.lift M Y.scalars X.atlas Y.atlas q y) :=
  (FlatFamily.simultaneous f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    Y.coherent y ((outside f M y).mp t).1).mp (fun w => t (Or.inr w)) q

theorem cuts (t : y ∉ exceptional f M) (q : ℕ) (I : Ideal (Y.LocalRing y))
    (P : LocalAdic.Equations Y.R y I) (o : P.closedAt Y.T) (n : ℕ) :
    Function.Bijective (LocalAdic.change f.lift M q Y.scalars y P X.atlas o n) :=
  (FlatFamily.all_cuts f.lift Y.scalars X.scalars X.atlas Y.atlas h m Y.coherent y
    ((outside f M y).mp t).1 q).mp (adic_beta h m t q).2 I P o n

theorem base_change (sq : IsPullback j g f i) (t : ∀ z, i.base z ∉ exceptional f M) (q : ℕ) :
    IsIso (BaseChange.change sq q M) :=
  BaseChange.of_beta sq h m q (fun z => ((outside f M _).mp (t z)).1)
    (fun z => (adic_beta h m (t z) q).2)

theorem comparison (i : Z ⟶ Y) (t : ∀ z, i.base z ∉ exceptional f M) (q : ℕ) :
    IsIso (BaseChange.comparison f i q M) :=
  base_change h m (FibreProduct.canonical f i) t q

theorem specialization (t : y ∉ exceptional f M) (q : ℕ) :
    Function.Bijective (Cohomology.beta f M q y) :=
  (beta_bijective f M q y).mpr (comparison h m (pointIn y) (fun _ => t) q)

theorem rank (t : y ∉ exceptional f M) (q : ℕ) :
    dimension f M q y = LocalRank.size Y.T Y.scalars ((image f q).obj M) y :=
  (LinearEquiv.ofBijective (Cohomology.beta f M q y) (specialization h m t q)).finrank_eq.symm

theorem dimension_of_free (t : y ∉ exceptional f M) (w : LocalRank.FreeNear ((image f q).obj M) y r) :
    dimension f M q y = r :=
  (rank h m t q).trans
    (LocalRank.size_of_near Y.T Y.scalars _ y Y.atlas (RingHom.ext (reduce_constant Y)) w)
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
