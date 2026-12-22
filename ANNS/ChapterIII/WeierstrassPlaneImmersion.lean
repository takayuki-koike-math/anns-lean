module

public import ANNS.ChapterIII.WeierstrassPlaneRegular

public import ANNS.ChapterIII.HolomorphicImmersion

/-! # ANNS v1.2 p.516. An unramified coordinate at every point -/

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

def ratio (j : Fin (2+1)) (i : Fin 2) (w : ℂ) : ℂ :=
  ratios (pivot j) (plane L w) i

theorem ratio_at_origin : HasDerivAt (ratio L 2 1) (-(1/2)) 0 := by
  apply (local_coordinate L).congr_of_eventuallyEq
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ)] with w hw
  rw [ratio,plane,ratios_pivot]
  change coordinates L w 1 / coordinates L w 2 = _
  by_cases h : w = 0
  · subst w
    simp [coordinates]
  have ha : w ∉ L.lattice := fun he ↦ hw ⟨he,h⟩
  rw [X₀_eq L h,Y₀_eq L h,show w * (w^2 * ℘[L] w) = w^3 * ℘[L] w by ring,
    mul_div_mul_left _ _ (pow_ne_zero 3 h)]
  simp [coordinates,ha]

theorem ratio_finite (hz : z ∉ L.lattice) :
    ratio L 0 0 =ᶠ[𝓝 z] ℘[L] ∧ ratio L 0 1 =ᶠ[𝓝 z] ℘'[L] := by
  constructor
  · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [ratio,plane,ratios_pivot]
    change coordinates L w 1 / coordinates L w 0 = _
    simp [coordinates,show w ∉ L.lattice from hw]
  · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [ratio,plane,ratios_pivot]
    change coordinates L w 2 / coordinates L w 0 = _
    simp [coordinates,show w ∉ L.lattice from hw]

theorem unramified (hz : z = 0 ∨ z ∉ L.lattice) :
    ∃ (j : Fin (2+1)) (i : Fin 2) (d : ℂ),
      plane L z ∈ (affine (pivot j)).e.source ∧ d ≠ 0 ∧ HasDerivAt (ratio L j i) d z := by
  rcases hz with rfl | hz
  · refine ⟨2,1,-(1/2),?_,by norm_num,ratio_at_origin L⟩
    apply (mem_chartDomain_mk _ _ _).mpr
    change coordinates L 0 2 ≠ 0
    simp [coordinates]
  have ha : plane L z ∈ (affine (pivot (n := 2) 0)).e.source := by
    apply (mem_chartDomain_mk _ _ _).mpr
    change coordinates L z 0 ≠ 0
    simp [coordinates,hz]
  obtain ⟨e,f⟩ := ratio_finite L hz
  rcases affine_immersion L hz with hi|hi
  · exact ⟨0,0,_,ha,hi,(first L hz).congr_of_eventuallyEq e⟩
  · exact ⟨0,1,_,ha,hi,(L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq f⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
