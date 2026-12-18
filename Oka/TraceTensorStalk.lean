module

public import Oka.FibreTensorCriterion
public import Oka.TraceOverStalkNaturality
public import Oka.TraceGermAction
public import Oka.TraceReductionStalk

/-! The stalk of a trace sheaf as the complex stalk of the original module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase CompactTrace StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (Z : Set X) (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R} (x : Z)
variable {U V : Opens X}

def stalk : G d M x.val ≃+ AbPoint.V x (CompactTrace.inv Z (under M)) :=
  (TraceOver.stalkEquiv d M x.val).trans
    (AddEquiv.ofBijective (onStalk Z (under M) x).hom.hom
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance))

theorem stalk_apply (z : G d M x.val) :
    stalk Z d M x z = (onStalk Z (under M) x).hom (TraceOver.forgetStalk d M x.val z) := rfl

theorem stalk_germ (h : x.val ∈ U) (s : Sec M U) :
    stalk Z d M x (germ d M h s) =
      TopCat.Presheaf.germ (CompactTrace.inv Z (under M)).obj (tr Z U) x h
        (onSec Z (under M) U s) := by
  rw [stalk_apply,TraceOver.forget_germ]
  exact onStalk_germ Z (under M) x h s

variable {M}

theorem stalk_natural (v : M ⟶ N) (z : G d M x.val) :
    AbPoint.map x (CompactTrace.map Z ((SheafOfModules.toSheaf R).map v)) (stalk Z d M x z) =
      stalk Z d N x (morph d x.val v z) := by
  obtain ⟨U,_,h,s,rfl⟩ := repr z (show x.val ∈ (⊤ : Opens X) from trivial)
  rw [morph_germ,stalk_germ,stalk_germ,AbPoint.germ_map]
  exact congrArg (fun t => TopCat.Presheaf.germ (CompactTrace.inv Z (under N)).obj (tr Z U) x h t)
    (onSec_natural Z ((SheafOfModules.toSheaf R).map v) U s).symm

variable (M)

theorem stalk_scalar (i : Z ⊆ (U : Set X)) (a : Coeff R U) (z : G d M x.val) :
    AbPoint.map x (TraceScalar.actionOn M i a) (stalk Z d M x z) =
      stalk Z d M x (act (StalkRing.germ R (i x.property) a) z) := by
  obtain ⟨V,j,h,s,rfl⟩ := repr z (i x.property)
  rw [← StalkRing.restrict R j h,act_germ,stalk_germ,stalk_germ,AbPoint.germ_map,
    TraceScalar.apply_small M i a j]
end Oka.Grauert.TraceTensor
