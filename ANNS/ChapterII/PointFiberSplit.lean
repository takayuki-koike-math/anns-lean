module

public import ANNS.ChapterII.PointFiberNakayama

/-! # ANNS II.3.98, II.3.107, II.3.110. Fiberwise injections, stalkwise splittings and detection of isomorphisms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S : LocRingSpC} (y : S.space) {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)

open IsLocalRing

def residueTensor (M : Modules.Mod S.space.toRingedSpace) :
    fiber S y M ≃ₗ[S.space.presheaf.stalk y]
      ResidueField (S.space.presheaf.stalk y) ⊗[S.space.presheaf.stalk y] stalk M y :=
  (TensorProduct.quotTensorEquivQuotSMul (stalk M y) (maximalIdeal _)).symm

theorem residueTensor_mk (z : stalk M y) :
    residueTensor y M (Submodule.Quotient.mk z) =
      (1 : ResidueField (S.space.presheaf.stalk y)) ⊗ₜ[S.space.presheaf.stalk y] z :=
  TensorProduct.quotTensorEquivQuotSMul_symm_mk _ _

theorem residueTensor_map (z : fiber S y M) :
    residueTensor y N (fiberMap y g z) =
      (pointMap y g).lTensor (ResidueField (S.space.presheaf.stalk y)) (residueTensor y M z) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [fiberMap_mk,residueTensor_mk,residueTensor_mk,LinearMap.lTensor_tmul]

theorem injective_iff [Module.Finite (S.space.presheaf.stalk y) (stalk M y)]
    [Module.Finite (S.space.presheaf.stalk y) (stalk N y)]
    [Module.Free (S.space.presheaf.stalk y) (stalk N y)] :
    Function.Injective (fiberMap y g) ↔
      ∃ l, l ∘ₗ pointMap y g = LinearMap.id := by
  rw [IsLocalRing.split_injective_iff_lTensor_residueField_injective]
  constructor
  · intro h z t e
    obtain ⟨a,rfl⟩ := (residueTensor y M).surjective z
    obtain ⟨b,rfl⟩ := (residueTensor y M).surjective t
    rw [← residueTensor_map,← residueTensor_map] at e
    exact congrArg (residueTensor y M) (h ((residueTensor y N).injective e))
  · intro h z t e
    apply (residueTensor y M).injective
    apply h
    rw [← residueTensor_map,← residueTensor_map,e]

theorem mono (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N)
    (h : ∀ y : S.space, Function.Injective (fiberMap y g)) : Mono g := by
  apply (TensorStalk.mono_iff g).mpr
  intro y
  have := finite_stalk (S := S) y hm
  have := finite_stalk (S := S) y hn
  have := free_stalk (S := S) y hn
  obtain ⟨l,hl⟩ := (injective_iff y g).mp (h y)
  exact Function.HasLeftInverse.injective ⟨l,LinearMap.congr_fun hl⟩

theorem iso_iff (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N) :
    IsIso g ↔ ∀ y : S.space, Function.Bijective (fiberMap y g) := by
  constructor
  · intro _ y
    exact (ConcreteCategory.isIso_iff_bijective ((functor y).map g)).mp inferInstance
  · intro h
    have := mono g hm hn (fun y ↦ (h y).1)
    have := (epi_iff g hn).mpr fun y ↦ (h y).2
    exact isIso_of_mono_of_epi g

end ANNS.ChapterII.Ringed.PointFiber
