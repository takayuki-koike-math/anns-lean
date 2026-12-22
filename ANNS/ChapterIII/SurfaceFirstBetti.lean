module

public import ANNS.ChapterIII.HandlePeriods

/-! # ANNS III.2.127. Calculating the first Betti number from the genus presentation of Chapter I -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

open Cell Cell.Rose Cell.Surface
variable {m : ℕ}

theorem abelian_assignment (z : Handle m → Multiplicative ℂ) :
    ∃! f : Pi1 (Model m) (origin m) →* Multiplicative ℂ, ∀ i, f (generator (boundary m) i) = z i := by
  apply assignment
  have hc (v w : Multiplicative ℂ) : Surface.comm v w = 1 := by
    rw [Surface.comm,mul_right_comm v w v⁻¹,mul_inv_cancel,one_mul,mul_inv_cancel]
  simp [hc]

variable [PathConnectedSpace X] (e : X ≃ₕ Model m) (x : X)

def surfacePeriods : SingularCohomology X ℂ 1 ≃ₗ[ℂ] (Handle m → ℂ) := by
  let E := (example_I_7_7 m e x).trans (fundamental m)
  apply periods x (fun i ↦ E.symm (generator (boundary m) i))
  intro z
  obtain ⟨f,hf,hu⟩ := abelian_assignment z
  refine ⟨f.comp E.toMonoidHom,fun i ↦ ?_,fun g hg ↦ ?_⟩
  · change f (E (E.symm _)) = _
    rw [MulEquiv.apply_symm_apply,hf]
  · have he : g.comp E.symm.toMonoidHom = f := hu _ hg
    ext a
    change g a = f (E a)
    rw [← he,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]

include e in
theorem genus_betti : singularBetti X 1 = 2 * m := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact (surfacePeriods e x).finrank_eq.trans ((Module.finrank_pi ℂ).trans (by
    simp [Handle,Nat.mul_comm]))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
