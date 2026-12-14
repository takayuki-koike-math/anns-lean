module

public import ANNS.ChapterI.MonoQuotient
public import ANNS.ChapterI.HurewiczNaturality
public import ANNS.ChapterI.UCTSingular

/-! # ANNS I.7.32 — characters of the fundamental group as singular H¹
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.Hurewicz
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X)
    (G : Type) [CommGroup G]

open CategoryTheory CategoryTheory.Abelian

theorem evaluation_one (A : Type) [AddCommGroup A] :
    Bijective (evalSingular X A 1) := by
  have hf : Module.Free ℤ (IntegralSingularHomology X 0) :=
    Module.Free.of_equiv (integralSingularHomologyZeroIso X).symm.toLinearEquiv
  let : Projective (ModuleCat.of ℤ (IntegralSingularHomology X 0)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨_,he,hs⟩ := universal_coefficients X A 0
  refine ⟨LinearMap.ker_eq_bot.mp ?_,hs⟩
  rw [← he]
  apply eq_bot_iff.mpr
  rintro _ ⟨x,rfl⟩
  rw [Ext.eq_zero_of_projective x,map_zero]
  exact Submodule.zero_mem _

def character (f : IntegralSingularHomology X 1 →ₗ[ℤ] Additive G) : Pi1 X b →* G where
  toFun g := (f (Hurewicz.map b g).toAdd).toMul
  map_one' := by rw [map_one]; exact congrArg Additive.toMul f.map_zero
  map_mul' g h := by
    rw [map_mul]
    exact congrArg Additive.toMul (f.map_add (Hurewicz.map b g).toAdd (Hurewicz.map b h).toAdd)

def integralMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [mA : Module ℤ A] [mB : Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' n a := by
    have ha : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
    have hb : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
    subst mA
    subst mB
    exact f.map_zsmul n a

def induced (ρ : Pi1 X b →* G) : IntegralSingularHomology X 1 →ₗ[ℤ] Additive G :=
  let h := (Group.Abelianization.lift ρ).comp (abelianizationEquiv b).symm.toMonoidHom
  integralMap
    (show IntegralSingularHomology X 1 →+ Additive G from {
      toFun x := Additive.ofMul (h (Multiplicative.ofAdd x))
      map_zero' := congrArg Additive.ofMul h.map_one
      map_add' x y := congrArg Additive.ofMul (h.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) })

theorem induced_map (ρ : Pi1 X b →* G) (a : Pi1 X b) :
    induced b G ρ (Hurewicz.map b a).toAdd = Additive.ofMul (ρ a) := by
  change Additive.ofMul (Group.Abelianization.lift ρ
    ((abelianizationEquiv b).symm (Hurewicz.map b a))) = _
  rw [← abelianizationEquiv_of, MulEquiv.symm_apply_apply]
  rfl

def characterEquiv : (Pi1 X b →* G) ≃ (IntegralSingularHomology X 1 →ₗ[ℤ] Additive G) where
  toFun := induced b G
  invFun := character b G
  left_inv ρ := by
    ext a
    exact congrArg Additive.toMul (induced_map b G ρ a)
  right_inv f := by
    apply LinearMap.ext
    intro y
    obtain ⟨a,ha⟩ := map_surjective b (Multiplicative.ofAdd y)
    rw [← show (Hurewicz.map b a).toAdd = y from congrArg Multiplicative.toAdd ha,
      induced_map]
    rfl

/-- The character itself is obtained by evaluation on the class of each loop. -/
def characterCohomology : (Pi1 X b →* G) ≃ SingularCohomology X (Additive G) 1 :=
  (characterEquiv b G).trans
    (Equiv.ofBijective _ (evaluation_one (X := X) (Additive G))).symm

end ANNS.CousinData.Flat
