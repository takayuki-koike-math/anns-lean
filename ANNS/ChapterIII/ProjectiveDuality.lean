module

public import ANNS.ChapterIII.ProjectiveManifold
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # ANNS III.2.3(iii). Hyperplanes and projectivization of the dual -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveAtlas

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

open Module

structure Hyperplane (V : Type) [AddCommGroup V] [Module ℂ V] where
  carrier : Submodule ℂ V
  codim : finrank ℂ (V ⧸ carrier) = 1

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def annihilator (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    {L : Submodule ℂ (Dual ℂ V) // finrank ℂ L = 1} ≃ Hyperplane V where
  toFun L := ⟨L.val.dualCoannihilator,by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L.val
    rw [L.property] at h
    exact Nat.add_right_cancel (L.val.dualCoannihilator.finrank_quotient_add_finrank.trans h.symm)⟩
  invFun W := ⟨W.carrier.dualAnnihilator,
    (Subspace.quotEquivAnnihilator W.carrier).finrank_eq.symm.trans W.codim⟩
  left_inv L := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq
  right_inv W := by
    cases W
    simp only [Subspace.dualAnnihilator_dualCoannihilator_eq]

def duality (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ℙ ℂ (Dual ℂ V) ≃ Hyperplane V :=
  (Projectivization.equivSubmodule ℂ _).trans (annihilator V)

theorem duality_mk (l : Dual ℂ V) (hl : l ≠ 0) :
    (duality V (Projectivization.mk ℂ l hl)).carrier = LinearMap.ker l := by
  change (Projectivization.mk ℂ l hl).submodule.dualCoannihilator = _
  rw [Projectivization.submodule_mk]
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext x
  simp [LinearMap.mem_ker]

end

variable [FiniteDimensional ℂ E]

def forgetContinuous (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : ℙ ℂ (E →L[ℂ] ℂ) ≃ ℙ ℂ (Dual ℂ E) where
  toFun := Projectivization.map LinearMap.toContinuousLinearMap.symm.toLinearMap
    LinearMap.toContinuousLinearMap.symm.injective
  invFun := Projectivization.map LinearMap.toContinuousLinearMap.toLinearMap
    LinearMap.toContinuousLinearMap.injective
  left_inv p := by induction p using Projectivization.ind with | h _ _ => rfl
  right_inv p := by induction p using Projectivization.ind with | h _ _ => rfl

def dualFrame (h : finrank ℂ E = n+1) : (E →L[ℂ] ℂ) ≃L[ℂ] H (n+1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := ℂ)).finrank_eq,
      Subspace.dual_finrank_eq,h,Module.finrank_pi,Fintype.card_fin])

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
