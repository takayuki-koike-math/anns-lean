module

public import Oka.RingedArrowGerms

/-! Semilinearity over the two stalk rings of a module arrow over an arbitrary ringed map. -/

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

theorem toGerm_act (a : StalkRing.stalk S (f x)) (s : G c (push σ N) (f x)) :
    toGerm σ c d x (act a s) = act (scalar σ x a) (toGerm σ c d x s) := by
  obtain ⟨U,h,b,t,rfl,rfl⟩ := StalkModule.representatives a s
  rw [act_germ,toGerm_germ,toGerm_germ,scalar_germ,act_germ,up_smul]

def stalkMap :
    let _ := structureAt c M (f x)
    let _ := structureAt d N x
    G c M (f x) →ₛₗ[scalar σ x] G d N x :=
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  { toFun z := toGerm σ c d x (morph c (f x) v z)
    map_add' z w := by rw [map_add,map_add]
    map_smul' a z := (congrArg (toGerm σ c d x) (act_natural c (f x) v a z)).trans
      (toGerm_act σ c d x _ _) }

theorem on_germ (h : f x ∈ U) (s : Sec M U) :
    stalkMap σ c d x v (germ c M h s) =
      germ d N (show x ∈ pre f U from h) (upstairs σ N U (action v U s)) := by
  change toGerm σ c d x (morph c (f x) v (germ c M h s)) = _
  rw [morph_germ,toGerm_germ]

theorem on_act (z : StalkRing.stalk S (f x)) (t : G c M (f x)) :
    stalkMap σ c d x v (act z t) = act (scalar σ x z) (stalkMap σ c d x v t) :=
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  (stalkMap σ c d x v).map_smulₛₗ z t

theorem natural (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
    (e : a ≫ w = v ≫ (direct σ).map b) (z : G c M (f x)) :
    stalkMap σ c d x w (morph c (f x) a z) = morph d x b (stalkMap σ c d x v z) := by
  obtain ⟨U,_,h,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,on_germ,on_germ,morph_germ]
  exact congrArg (fun t => germ d N' (show x ∈ pre f U from h) (upstairs σ N' U t))
    (congrArg (fun j => action j U s) e)
end Oka.Grauert.Ringed
