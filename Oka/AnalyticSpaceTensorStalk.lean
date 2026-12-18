module

public import Oka.AnalyticSpaceTensorPoints

/-! Stalk of the tensor sheaf as a tensor product over the analytic local ring, without a finiteness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}
variable {x : X}

open scoped TensorProduct

theorem inductionAt {C : productAt M N x → Prop} (z : productAt M N x)
    (pure : ∀ (s : G X.scalars M x) (t : G X.scalars N x), C (pureAt s t))
    (add : ∀ a b, C a → C b → C (a+b)) : C z := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact TensorProduct.inductionOn z pure add

theorem stalk_ext (E : ∀ x : X, ModuleCat.{0} (stalk X.R x))
    (a b : ∀ x, PointFamily.linearAt X.scalars (obj M N) E x)
    (e : ∀ (x : X) (U : Opens X) (h : x ∈ U) (s : Sec M U) (t : Sec N U),
      a x (ComplexStalk.germ X.scalars _ h (pair s t)) =
        b x (ComplexStalk.germ X.scalars _ h (pair s t)))
    (x : X) (z : G X.scalars (obj M N) x) : a x z = b x z := by
  have eq : PointFamily.assign X.scalars E a = PointFamily.assign X.scalars E b := by
    apply Tensor.ext
    intro U s t
    funext p
    exact e p.val U p.property s t
  exact (PointFamily.assign_apply X.scalars E a x z).symm.trans
    ((congrArg (fun w => PointFamily.atStalk X.scalars E x w z) eq).trans
      (PointFamily.assign_apply X.scalars E b x z))

variable (M N)

abbrev toStalk (x : X) := (canonical M N).linear x

theorem toStalk_pair (h : x ∈ U) (s : Sec M U) (t : Sec N U) :
    toStalk M N x (pureAt (ComplexStalk.germ X.scalars M h s)
      (ComplexStalk.germ X.scalars N h t)) =
      ComplexStalk.germ X.scalars (obj M N) h (pair s t) := (canonical M N).on_germs h s t

theorem left_inverse (x : X) : Function.LeftInverse (fromStalk M N x) (toStalk M N x) := by
  intro z
  induction z using inductionAt with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | pure s t =>
    obtain ⟨U,h,m,n,rfl,rfl⟩ := common_pair s t
    rw [toStalk_pair,fromStalk_pair]

theorem right_inverse (x : X) : Function.RightInverse (fromStalk M N x) (toStalk M N x) := by
  intro z
  let E := Ringed.atModule X.scalars (obj M N)
  let a (x : X) := (toStalk M N x).comp (fromStalk M N x)
  let b (x : X) : E x →ₗ[stalk X.R x] E x := LinearMap.id
  refine stalk_ext (M := M) (N := N) E a b ?_ x z
  intro y U h s t
  change toStalk M N y (fromStalk M N y (ComplexStalk.germ X.scalars (obj M N) h (pair s t))) =
    ComplexStalk.germ X.scalars (obj M N) h (pair s t)
  rw [fromStalk_pair,toStalk_pair]

def stalkEquiv (x : X) :
    productAt M N x ≃ₗ[stalk X.R x] Ringed.atModule X.scalars (obj M N) x :=
  LinearEquiv.ofLinearMap (toStalk M N x) (fromStalk M N x)
    (LinearMap.ext (right_inverse M N x)) (LinearMap.ext (left_inverse M N x))

theorem stalkEquiv_pair (h : x ∈ U) (s : Sec M U) (t : Sec N U) :
    stalkEquiv M N x (pureAt (ComplexStalk.germ X.scalars M h s)
      (ComplexStalk.germ X.scalars N h t)) =
      ComplexStalk.germ X.scalars (obj M N) h (pair s t) := toStalk_pair _ _ _ _ _
end Tensor
end Oka.Grauert.AnalyticSpace
