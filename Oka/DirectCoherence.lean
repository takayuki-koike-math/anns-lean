module

public import Oka.DirectGeneration
public import Oka.GeneratedKernel

/-! The finite mapping theorem for arbitrary coherent modules on a reduced analytic subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Opens B}
open Transfer Second AnalyticSheaf SiteSections Intrinsic
namespace FiniteOn
variable (h : FiniteOn π Z D)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
local notation "𝒪" => structureSheaf (E := B) D
local notation "M" => h.directRing

theorem direct_kernel (U : Opens D) (n : ℕ)
    (φ : SheafOfModules.free (R := (𝒪).over U) (Fin n) ⟶ (M).over U) :
    (kernel φ).IsFiniteType := by
  choose f hf hreg using fun i => exists_function h U
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i))
  apply kernel_of_generated D U φ (Along π Z (LinearTest f))
  · intro W x
    have hφ (r : W.left) (z : Points π Z r.val.val) :
        h.value r z (φ.val.app (op W) x) =
          ∑ i, f i z.val * sectionValue r (freeCoordinate ((𝒪).over U) W i x) := by
      rw [freeHom_apply ((𝒪).over U)]
      change h.value r z (∑ i, freeCoordinate ((𝒪).over U) W i x •
        (show (M).val.obj (op W.left) from
          φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he := freeHom_basis_res ((𝒪).over U) ((M).over U) φ
        (Over.homMk W.hom : W ⟶ sliceTop U) i
      rw [value_smul, ← he]
      rw [mul_comm]
      exact congrArg (· * sectionValue r (freeCoordinate ((𝒪).over U) W i x))
        (hf i ⟨r.val, W.hom.le r.property⟩ z)
    constructor
    · intro he r z hz hπ
      exact (hφ r ⟨z,hz,hπ⟩).symm.trans (by rw [he]; rfl)
    · intro he
      apply value_ext h
      intro r z
      exact (hφ r z).trans (he r z z.property.1 z.property.2)
  · intro p
    exact (h.relations p.val.property f (fun z hz i => hreg i p z hz)).generated

theorem directImage_coherent : Coherent (𝒪) (M) :=
  ⟨direct_isFiniteType h, direct_kernel h⟩

/-- The finite mapping theorem for arbitrary coherent sheaves on Z. -/
theorem coherent {F : SheafOfModules (structureOn V Z)} (hF : Coherent (structureOn V Z) F) :
    Coherent (𝒪) (h.directImage F) :=
  push_coherent h.ringMap h.finiteOver h.directImage_coherent hF

theorem weak_coherent : Coherent (𝒪) (h.directImage (weakHolomorphic V Z)) :=
  h.coherent (oka_third_flat V Z h.space)

end FiniteOn

end Oka.FiniteMap
