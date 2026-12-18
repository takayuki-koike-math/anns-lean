module

public import Oka.SubspaceGeneration
public import Oka.FiniteGrauert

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
variable {π : V → B} {Z : Set V} {D : Set B}
open Transfer Second AnalyticSheaf SiteSections Intrinsic
namespace FiniteOn
variable (h : FiniteOn π Z D)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
local notation "𝒪" => structureOn B D
local notation "M" => h.subspaceRing

theorem subspace_kernel (U : Opens D) (n : ℕ)
    (φ : SheafOfModules.free (R := (𝒪).over U) (Fin n) ⟶ (M).over U) :
    (kernel φ).IsFiniteType := by
  choose f hf hreg using fun i => sub_function h U
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i))
  apply kernel_on_subset B D U φ (Along π Z (LinearTest f))
    (fun z hz _ w hw e => (hz (e ▸ h.maps hw)).elim)
  · intro W x
    have hφ (r : W.left) (z : Points π Z r.val.val) :
        h.evalSub r z (φ.val.app (op W) x) =
          ∑ i, f i z.val * scalarValue B D r (freeCoordinate ((𝒪).over U) W i x) := by
      rw [freeHom_apply ((𝒪).over U)]
      change h.evalSub r z (∑ i, freeCoordinate ((𝒪).over U) W i x •
        (show (M).val.obj (op W.left) from
          φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he := freeHom_basis_res ((𝒪).over U) ((M).over U) φ
        (Over.homMk W.hom : W ⟶ sliceTop U) i
      rw [evalSub_smul, ← he]
      rw [mul_comm]
      exact congrArg (· * scalarValue B D r (freeCoordinate ((𝒪).over U) W i x))
        (hf i ⟨r.val, W.hom.le r.property⟩ z)
    constructor
    · intro he r z hz hπ
      exact (hφ r ⟨z,hz,hπ⟩).symm.trans (by rw [he]; rfl)
    · intro he
      apply evalSub_ext h
      intro r z
      exact (hφ r z).trans (he r z z.property.1 z.property.2)
  · intro p
    exact chartGenerated_of_generated (h.relations p.val.property f (fun z hz i => hreg i p z hz)).generated

theorem subspaceImage_coherent : Coherent (𝒪) (M) :=
  ⟨subspace_isFiniteType h, subspace_kernel h⟩

/-- The finite mapping theorem for arbitrary coherent sheaves on Z. -/
theorem subspace_coherent {F : SheafOfModules (structureOn V Z)} (hF : Coherent (structureOn V Z) F) :
    Coherent (𝒪) (h.subspaceImage F) :=
  push_coherent h.subspaceMap h.finiteOver h.subspaceImage_coherent hF

theorem subspace_weak_coherent : Coherent (𝒪) (h.subspaceImage (weakHolomorphic V Z)) :=
  h.subspace_coherent (oka_third_flat V Z h.space)

abbrev derivedSubspaceImage (q : ℕ) (F : SheafOfModules.{0} (structureOn V Z)) :=
  ((direct h.subspaceMap).rightDerived q).obj F

/-- Grauert in every degree for a finite holomorphic map between reduced analytic
subsets. Local equations on the target are needed only at points of the target. -/
theorem subspace_grauert (hD : ∀ p ∈ D, AnalyticSetAt D p) (q : ℕ)
    {F : SheafOfModules (structureOn V Z)} (hF : Coherent (structureOn V Z) F) :
    Coherent (structureOn B D) (h.derivedSubspaceImage q F) := by
  cases q with
  | zero =>
    exact coherent_via_iso ((derived_zero h.subspaceMap h.finiteOver).app F)
      (h.subspace_coherent hF)
  | succ n =>
    exact coherent_zero (structure_coherent B D hD)
      (higher_zero h.subspaceMap h.finiteOver n F)

end FiniteOn

end Oka.FiniteMap
