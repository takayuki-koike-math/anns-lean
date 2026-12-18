module

public import Oka.FlatnessLength

/-! Extend tensor injectivity from the residue field to all modules of finite length by induction on a composition series. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

open scoped TensorProduct


variable (i : K →ₗ[R] F)

theorem commutes (g : M →ₗ[R] N) (x : M ⊗[R] K) :
    i.lTensor N (g.rTensor K x) = g.rTensor F (i.lTensor M x) :=
  DFunLike.congr_fun ((LinearMap.lTensor_comp_rTensor _ g i).trans
    (LinearMap.rTensor_comp_lTensor _ g i).symm) x

theorem extend [Module.Flat R F] (P : Submodule R M)
    (hP : Function.Injective (i.lTensor P))
    (hQ : Function.Injective (i.lTensor (M ⧸ P))) :
    Function.Injective (i.lTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hz : P.mkQ.rTensor K x = 0 := by
    apply hQ
    rw [commutes,hx,map_zero,map_zero]
  obtain ⟨y,rfl⟩ := (rTensor_exact K (LinearMap.exact_subtype_mkQ P)
    P.mkQ_surjective x).mp hz
  rw [commutes] at hx
  have he := Module.Flat.rTensor_preserves_injective_linearMap (M := F)
    P.subtype P.subtype_injective
  rw [map_eq_zero_iff _ he,map_eq_zero_iff _ hP] at hx
  rw [hx,map_zero]

variable [IsLocalRing R] (h : Function.Injective (i.lTensor (R ⧸ maximalIdeal R)))
include h

theorem simple [IsSimpleModule R M] :
    Function.Injective (i.lTensor M) := by
  obtain ⟨J,hJ,e⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := M)).mp inferInstance
  rw [eq_maximalIdeal hJ] at e
  obtain ⟨e⟩ := e
  intro x y he
  have t : Function.Injective (e.toLinearMap.rTensor K) := (e.rTensor K).injective
  apply t
  apply h
  rw [commutes,commutes,he]

theorem finite_length [Module.Flat R F] (t : IsFiniteLength R M) :
    Function.Injective (i.lTensor M) := by
  induction t with
  | of_subsingleton => exact Function.injective_of_subsingleton _
  | @of_simple_quotient L _ _ P _ _ ih => exact extend i P ih (simple i h)
end Oka.Grauert.Flatness
