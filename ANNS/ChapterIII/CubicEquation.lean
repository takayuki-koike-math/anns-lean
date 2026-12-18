module

public import ANNS.ChapterIII.ProjectiveLift
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.AnalyticZeroSet

/-! # ANNS III.2.47. The homogeneous projective cubic -/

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

abbrev P (n : ℕ) := ℙ ℂ (H (n+1))

def cubic (v : H 3) : ℂ := v 1 ^ 2 * v 2 - v 0 ^ 2 * (v 0 + v 2)

def curve : Set (P 2) := {p | cubic p.rep = 0}

theorem cubic_smul (a : ℂ) (v : H 3) : cubic (a • v) = a ^ 3 * cubic v := by
  simp only [cubic,Pi.smul_apply,smul_eq_mul]
  ring

theorem mem_mk {v : H 3} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ curve ↔ cubic v = 0 := by
  change cubic (Projectivization.mk ℂ v hv).rep = 0 ↔ _
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha,Units.smul_def,cubic_smul,mul_eq_zero]
  simp [a.ne_zero]

def homogeneous (v : H 2) : H 3 :=
  ![v 1 * (v 0 ^ 2 - v 1 ^ 2),v 0 * (v 0 ^ 2 - v 1 ^ 2),v 1 ^ 3]

theorem homogeneous_smul (a : ℂ) (v : H 2) :
    homogeneous (a • v) = a ^ 3 • homogeneous v := by
  funext i
  fin_cases i <;> simp [homogeneous] <;> ring

theorem nonzero {v : H 2} (hv : v ≠ 0) : homogeneous v ≠ 0 := by
  intro he
  have ht : v 1 = 0 := by simpa [homogeneous] using congrFun he 2
  have hs : v 0 = 0 := by simpa [homogeneous,ht] using congrFun he 1
  exact hv (by funext i; fin_cases i <;> simp [ht,hs])

def nu (p : P 1) : P 2 :=
  Projectivization.mk ℂ (homogeneous p.rep) (nonzero p.rep_ne_zero)

theorem nu_mk {v : H 2} (hv : v ≠ 0) :
    nu (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (homogeneous v) (nonzero hv) := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨(a : ℂ) ^ 3,by rw [← ha,Units.smul_def,homogeneous_smul]⟩

theorem nu_mem (p : P 1) : nu p ∈ curve := by
  apply (mem_mk (nonzero p.rep_ne_zero)).mpr
  simp [cubic,homogeneous]
  ring

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
