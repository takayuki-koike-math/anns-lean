module

public import Oka.ProductGermExtension
public import Oka.JetTensorComparison

/-! Tensor comparison for an analytic product. It is injective for every vertical ideal and bijective for ideals of finite colength. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

open scoped TensorProduct

variable (x : X) (y : Y) (L : Ideal (baseStalk B y))

abbrev tensor (a : Atlas A) (b : Atlas B) (x : X) (y : Y) (L : Ideal (baseStalk B y)) :=
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  baseStalk A x ⊗[ℂ] (baseStalk B y ⧸ L)

abbrev compare :
    tensor a b x y L →+* P a b x y ⧸ L.map (snd a b x y) :=
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  JetTensor.compare ℂ (fst a b x y) (snd a b x y) L (scalar_compat a b x y)

theorem compare_injective : Function.Injective (compare a b x y L) := by
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  apply JetTensor.compare_injective ℂ (fst a b x y) (snd a b x y) (scalar_compat a b x y) L
  intro I t r s
  exact vanish_finset a b (JetTensor.left ℂ (baseStalk A x) L)
    (JetTensor.right ℂ (baseStalk A x) L) (JetTensor.balance ℂ L (baseStalk A x))
    L (JetTensor.right_kills ℂ L (baseStalk A x)) t r s

theorem compare_bijective {n : ℕ} (k : maximalAt B y ^ n ≤ L) :
    Function.Bijective (compare a b x y L) := by
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  exact ⟨compare_injective a b x y L,JetTensor.compare_surjective ℂ
    (fst a b x y) (snd a b x y) (scalar_compat a b x y) L _ (dense a b x y) k⟩

/-- A tensor description retaining nilpotents of the entire vertical thickening. -/
def tensorEquiv {n : ℕ} (k : maximalAt B y ^ n ≤ L) :
    tensor a b x y L ≃+* P a b x y ⧸ L.map (snd a b x y) :=
  RingEquiv.ofBijective _ (compare_bijective a b x y L k)

theorem tensorEquiv_mk {n : ℕ} (k : maximalAt B y ^ n ≤ L)
    (r : baseStalk A x) (s : baseStalk B y) :
    let _ := (scalar a x).toAlgebra
    let _ := (scalar b y).toAlgebra
    tensorEquiv a b x y L k (r ⊗ₜ[ℂ] (Ideal.Quotient.mk L s)) =
      Ideal.Quotient.mk _ (fst a b x y r * snd a b x y s) := by
  let _ := (scalar a x).toAlgebra
  let _ := (scalar b y).toAlgebra
  exact JetTensor.compare_mk ℂ _ _ (scalar_compat a b x y) L r s
end Oka.Grauert.ProductGerm
