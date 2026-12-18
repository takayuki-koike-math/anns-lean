module

public import Oka.IdealOverTest
public import Oka.ChangeScalarsTest

/-! Stalkwise extension of scalars and quotient rings on a morphism of ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule IdealFamily JetInterpolation StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Ringed.Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {P P₁ : Ideals S} {Q Q₁ : Ideals R}

variable {A : Functions X} {B : Functions Y} (T : Thickening R A) (D : Thickening S B)
open scoped TensorProduct

def tensor :
    let _ := ring D (f x)
    let _ := ring T x
    let _ := (Ringed.scalar σ x).toAlgebra
    let _ := structureAt c M (f x)
    let _ := structureAt d N x
    StalkRing.stalk R x ⊗[StalkRing.stalk S (f x)] G c M (f x) →ₗ[StalkRing.stalk R x] G d N x := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  exact ChangeScalars.extend (Ringed.stalkMap σ c d x v)

theorem tensor_tmul (a : StalkRing.stalk R x) (z : G c M (f x)) :
    let _ := ring D (f x)
    let _ := ring T x
    let _ := (Ringed.scalar σ x).toAlgebra
    let _ := structureAt c M (f x)
    let _ := structureAt d N x
    tensor σ c d x v T D (a ⊗ₜ[StalkRing.stalk S (f x)] z) = a • Ringed.stalkMap σ c d x v z := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  exact ChangeScalars.on_tmul (Ringed.stalkMap σ c d x v) a z

def quotients (l : Maps σ P Q) :
    let _ := ring D (f x)
    let _ := ring T x
    (StalkRing.stalk S (f x) ⧸ P (f x)) →+* (StalkRing.stalk R x ⧸ Q x) := by
  let _ := ring D (f x)
  let _ := ring T x
  exact Ideal.quotientMap (Q x) (Ringed.scalar σ x) (I := P (f x)) (fun _ hs => l x _ hs)

theorem modulo_of_tensor (l : Maps σ P Q)
    (i : Function.Bijective (quotients σ x T D l))
    (j : Function.Bijective (tensor σ c d x v T D)) :
    Modulo σ c d x v P Q := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  have e : ChangeScalars.QuotientTest (Ringed.scalar σ x) (P (f x)) (Q x) :=
    (ChangeScalars.quotient_iff (fun _ hs => l x _ hs)).mpr i
  exact ⟨ChangeScalars.tensor_lift (Ringed.stalkMap σ c d x v) e j.2,
    ChangeScalars.tensor_reflect (Ringed.stalkMap σ c d x v) e j⟩
end Oka.Grauert.IdealOver
