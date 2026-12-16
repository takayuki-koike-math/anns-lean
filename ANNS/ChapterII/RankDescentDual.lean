module

public import ANNS.ChapterII.RankDescentTransport

/-! # ANNS II.3.103. Dual bases and the evaluation formula in coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open InternalHom (eval)

namespace Triv
variable (e : Triv M U r)

def dual : Triv (InternalHom.dual M) U r :=
  reindex e.toChart.dualChart Equiv.ulift

def basis (h : T ≤ U) (i : Fin r) : sec M T :=
  (e.coord h).symm (Pi.single i 1)

theorem basis_eq (h : T ≤ U) (i : Fin r) :
    e.toChart.basis h (ULift.up i) = e.basis h i := by
  apply (e.coord h).injective
  funext j
  rw [basis,LinearEquiv.apply_symm_apply]
  change e.toChart.coord h (e.toChart.basis h (ULift.up i)) (ULift.up j) = _
  rw [InternalHom.Chart.coord_basis]
  by_cases he : j = i <;> simp [he]

theorem dual_coord (h : T ≤ U) (f : sec (InternalHom.dual M) T) (i : Fin r) :
    e.dual.coord h f i = eval f le_rfl (e.basis h i) := by
  rw [← basis_eq]
  rfl

theorem expansion (h : T ≤ U) (a : sec M T) :
    ∑ i, e.coord h a i • e.basis h i = a := by
  apply (e.coord h).injective
  funext j
  simp [map_sum,Finset.sum_apply,basis,Pi.single_apply]

theorem evaluation (h : T ≤ U) (f : sec (InternalHom.dual M) T) (a : sec M T) :
    eval f le_rfl a = e.dual.coord h f ⬝ᵥ e.coord h a := by
  have he := congrArg (eval f (le_refl T)) (e.expansion h a)
  rw [map_sum] at he
  refine he.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm,e.dual_coord]

end Triv

end ANNS.ChapterII.Ringed.RankDescent
