module

public import Oka.AnalyticSpaceTensorMap

/-! Compatibility with linear maps on stalks and an induction principle by germs of pure tensors. -/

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

def homAt (f : M ⟶ N) (x : X) :
    let _ := structureAt X.scalars M x
    let _ := structureAt X.scalars N x
    G X.scalars M x →ₗ[stalk X.R x] G X.scalars N x := by
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact { toFun := morph X.scalars x f
          map_add' := map_add _
          map_smul' := act_natural X.scalars x f }

def mapAt (f : M ⟶ M') (g : N ⟶ N') (x : X) :
    productAt M N x →ₗ[stalk X.R x] productAt M' N' x :=
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  let _ := structureAt X.scalars M' x
  let _ := structureAt X.scalars N' x
  TensorProduct.map (homAt f x) (homAt g x)

theorem mapAt_pure (f : M ⟶ M') (g : N ⟶ N') (s : G X.scalars M x) (t : G X.scalars N x) :
    mapAt f g x (pureAt s t) = pureAt (morph X.scalars x f s) (morph X.scalars x g t) := rfl

theorem natural (f : M ⟶ M') (g : N ⟶ N') (x : X) (z : productAt M N x) :
    morph X.scalars x (map f g) (stalkEquiv M N x z) =
      stalkEquiv M' N' x (mapAt f g x z) := by
  induction z using inductionAt with
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add,ha,hb]
  | pure s t =>
    obtain ⟨U,h,m,n,rfl,rfl⟩ := common_pair s t
    rw [stalkEquiv_pair,morph_germ,map_pair,mapAt_pure,morph_germ,morph_germ,stalkEquiv_pair]

theorem induction {C : G X.scalars (obj M N) x → Prop} (z : G X.scalars (obj M N) x)
    (pure : ∀ (U : Opens X) (h : x ∈ U) (s : Sec M U) (t : Sec N U),
      C (ComplexStalk.germ X.scalars (obj M N) h (pair s t)))
    (add : ∀ a b, C a → C b → C (a+b)) : C z := by
  obtain ⟨w,rfl⟩ := (stalkEquiv M N x).surjective z
  induction w using inductionAt with
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | pure s t =>
    obtain ⟨U,h,m,n,rfl,rfl⟩ := common_pair s t
    rw [stalkEquiv_pair]
    exact pure U h m n
end Tensor
end Oka.Grauert.AnalyticSpace
