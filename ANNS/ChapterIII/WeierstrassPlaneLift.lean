module

public import ANNS.ChapterIII.WeierstrassPlaneQuotient

/-! # ANNS v1.2 p.516. Local analytic lifts of the three sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}


open ANNS.Projective ANNS.ChapterII ComplexTangent
open scoped LinearAlgebra.Projectivization
open FiberExpansion.Elliptic
open ProjectiveAtlas

theorem representative (p : Torus L) :
    ∃ z, project L z = p ∧ (z = 0 ∨ z ∉ L.lattice) := by
  by_cases hp : p = 0
  · exact ⟨0,hp.symm,Or.inl rfl⟩
  obtain ⟨z,rfl⟩ := project_surjective L p
  refine ⟨z,rfl,Or.inr fun hz ↦ hp ?_⟩
  change project L z = project L 0
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hz)

def liftAt (z w : ℂ) : H 3 :=
  if z = 0 then ![w ^ 3,w * X₀ L w,Y₀ L w] else ![1,℘[L] w,℘'[L] w]

theorem liftAt_analytic (hz : z = 0 ∨ z ∉ L.lattice) :
    AnalyticAt ℂ (liftAt L z) z := by
  apply (analyticAt_pi_iff (f := fun i w ↦ liftAt L z w i)).mpr
  intro i
  rcases hz with rfl|hz
  · fin_cases i <;> simp [liftAt]
    · exact analyticAt_id.pow _
    · exact analyticAt_id.mul (X₀_analytic L)
    · exact Y₀_analytic L
  have h0 : z ≠ 0 := fun h ↦ hz (h.symm ▸ zero_mem _)
  fin_cases i <;> simp [liftAt,h0]
  · exact analyticAt_const
  · exact L.analyticOnNhd_weierstrassP _ hz
  · exact L.analyticOnNhd_derivWeierstrassP _ hz

theorem liftAt_ne (z : ℂ) : liftAt L z z ≠ 0 := by
  intro h
  by_cases h0 : z = 0
  · subst z
    have e := congrFun h 2
    norm_num [liftAt,Y₀_zero] at e
  · simpa [liftAt,h0] using congrFun h 0

theorem liftAt_line (hz : z = 0 ∨ z ∉ L.lattice) :
    ∀ᶠ w in 𝓝 z, liftAt L z w ∈ (plane L w).submodule := by
  rcases hz with rfl|hz
  · filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ)] with w hw
    rw [plane,Projectivization.submodule_mk,Submodule.mem_span_singleton]
    by_cases h : w = 0
    · subst w
      exact ⟨-2,by funext i; fin_cases i <;> simp [liftAt,Y₀_zero,coordinates]⟩
    have ha : w ∉ L.lattice := fun he ↦ hw ⟨he,h⟩
    refine ⟨w^3,?_⟩
    funext i
    fin_cases i <;> simp [liftAt,X₀_eq L h,Y₀_eq L h,coordinates,ha]
    ring
  have h0 : z ≠ 0 := by rintro rfl; exact hz (zero_mem _)
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  have h : liftAt L z w = coordinates L w := by
    simp [liftAt,coordinates,h0,show w ∉ L.lattice from hw]
  rw [h]
  exact Tautological.mem_line _ (coordinates_ne L w)

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
