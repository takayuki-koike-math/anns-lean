module

public import Oka.FibreCohomologyBundleChange

/-! An arbitrary presentation of a fibre product over a further base, with no reducedness required of that base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {S : ShortComplex (SheafOfModules.{0} X.R)}
variable {d : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z} {a' : T ⟶ X}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
variable (a : Adapted f u k)
variable (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k))

def Adapted.universal (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N)
    (a : Adapted f u k) (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k)) (q : ℕ) :
    Change i ((image g q).map ((pull j).map u)) ((image b q).map ((pull a').map u)) := by
  have e := o.of_right' s
  have t := a.change h m l n s e q
  rw [IsPullback.lift_fst] at t
  exact t

include h m l n a s o

theorem Adapted.universal_rank (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) :
    BundleMap.ConstantRank (Y := D) ((image b q).map ((pull a').map u)) :=
  (a.universal h m l n s o q).constant (a.constant_rank h m l n s t q)

theorem Adapted.universal_ranks (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) (y : D) :
    fibreRank (kernel ((image b q).map ((pull a').map u))) y = nullities f u (k.base (i.base y)) q ∧
    fibreRank (Abelian.image ((image b q).map ((pull a').map u))) y = images f u (k.base (i.base y)) q ∧
    fibreRank (cokernel ((image b q).map ((pull a').map u))) y = cokernels f u (k.base (i.base y)) q :=
  (a.restrict h m l n i).ranks h m l n o q y (a.universal_rank h m l n s o t q)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
