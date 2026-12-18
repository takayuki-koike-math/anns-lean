module

public import ANNS.ChapterIII.CubicFibres

/-! # ANNS III.2.47. Explicit affine coordinates and the point at infinity -/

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

theorem nu_affine {v : H 2} (hv : v ≠ 0) (ht : v 1 ≠ 0) :
    let u := v 0 / v 1
    nu (Projectivization.mk ℂ v hv) = plane ![u ^ 2 - 1,u * (u ^ 2 - 1)] := by
  have he : Projectivization.mk ℂ v hv = param (v 0 / v 1) := by
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨v 1,?_⟩
    funext i
    fin_cases i <;> simp
    field_simp
  rw [he]
  exact nu_param _

theorem plane_node {z : H 2} (hz : z ∈ affinePart) : plane z = node ↔ z 0 = 0 := by
  rw [node,plane_inj.eq_iff]
  constructor
  · rintro rfl
    rfl
  intro hx
  have hy : z 1 ^ 2 = 0 := by
    change z 1 ^ 2 = z 0 ^ 2 * (1 + z 0) at hz
    simpa [hx] using hz
  have h : z 1 = 0 := by simpa using hy
  funext i
  fin_cases i <;> simp [h,hx]

theorem inverse_plane (z : H 2) (hx : z 0 ≠ 0) :
    inverse (plane z) = param (z 1 / z 0) := by
  have h : swapXY ![z 0,z 1,1] ≠ 0 := fun he ↦ hx (congrFun he 1)
  rw [plane_mk,inverse_mk _ h]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z 0,?_⟩
  funext i
  fin_cases i <;> simp [swapXY]
  field_simp

theorem infinity_unique {v : H 3} (hv : v ≠ 0) (h : Projectivization.mk ℂ v hv ∈ curve)
    (hz : v 2 = 0) : Projectivization.mk ℂ v hv = far := by
  have hx : v 0 = 0 := by
    simpa [cubic,hz] using (mem_mk hv).mp h
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨v 1,?_⟩
  funext i
  fin_cases i <;> simp [hx,hz]

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
