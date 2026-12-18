module

public import ANNS.ChapterIII.CubicEquation

/-! # ANNS III.2.47. The affine chart and the points of the nodal cubic -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

def zChart : Frame (H 3) 2 := pivot 2

def plane (z : H 2) := point zChart z

def affinePart : Set (H 2) := {z | z 1 ^ 2 = z 0 ^ 2 * (1 + z 0)}

def node : P 2 := plane 0

def param (t : ℂ) : P 1 := Projectivization.mk ℂ ![t,1] (by
  intro h; simpa using congrFun h 1)

def infinity : P 1 := Projectivization.mk ℂ ![1,0] (by
  intro h; simpa using congrFun h 0)

def far : P 2 := Projectivization.mk ℂ ![0,1,0] (by
  intro h; simpa using congrFun h 1)

theorem plane_mk (z : H 2) : plane z = Projectivization.mk ℂ ![z 0,z 1,1]
    (by intro h; simpa using congrFun h 2) := by
  have he : vector zChart z = ![z 0,z 1,1] := by
    apply zChart.injective
    rw [vector,ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,(one_smul _ _).trans he.symm⟩

theorem plane_inj : Function.Injective plane :=
  Function.LeftInverse.injective (f := plane) (g := ratios zChart) (ratios_point zChart)

theorem plane_mem (z : H 2) : plane z ∈ curve ↔ z ∈ affinePart := by
  rw [plane_mk,mem_mk]
  simp [cubic,affinePart,sub_eq_zero,add_comm]

theorem node_mem : node ∈ curve := (plane_mem _).mpr (by simp [affinePart])

theorem nu_infinity : nu infinity = far := by
  rw [infinity,nu_mk,far]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by funext i; fin_cases i <;> simp [homogeneous]⟩

theorem nu_param (t : ℂ) :
    nu (param t) = plane ![t ^ 2 - 1,t * (t ^ 2 - 1)] := by
  rw [param,nu_mk,plane_mk]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by funext i; fin_cases i <;> simp [homogeneous]⟩

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
