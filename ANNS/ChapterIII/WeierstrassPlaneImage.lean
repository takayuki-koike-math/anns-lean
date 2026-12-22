module

public import ANNS.ChapterIII.WeierstrassPlaneValues

public import ANNS.ChapterIII.ProjectiveLift

/-! # ANNS v1.2 p.516. Projective image, including the point at infinity -/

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

abbrev P2 := ℙ ℂ (H 3)

def coordinates (z : ℂ) : H 3 :=
  if z ∈ L.lattice then ![0,0,1] else ![1,℘[L] z,℘'[L] z]

theorem coordinates_ne (z : ℂ) : coordinates L z ≠ 0 := by
  intro h
  by_cases hz : z ∈ L.lattice
  · simpa [coordinates,hz] using congrFun h 2
  · simpa [coordinates,hz] using congrFun h 0

def plane (z : ℂ) : P2 := Projectivization.mk ℂ (coordinates L z) (coordinates_ne L z)

def equation (v : H 3) : ℂ :=
  v 2 ^ 2 * v 0 - 4 * v 1 ^ 3 + L.g₂ * v 1 * v 0 ^ 2 + L.g₃ * v 0 ^ 3

def cubic : Set P2 := {p | equation L p.rep = 0}

theorem homogeneous (t : ℂ) (v : H 3) :
    equation L (t • v) = t ^ 3 * equation L v := by
  simp only [equation,Pi.smul_apply,smul_eq_mul]
  ring

theorem cubic_mk {v : H 3} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ cubic L ↔ equation L v = 0 := by
  change equation L (Projectivization.mk ℂ v hv).rep = 0 ↔ _
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha,Units.smul_def,homogeneous,mul_eq_zero]
  simp [a.ne_zero]

theorem plane_mem (z : ℂ) : plane L z ∈ cubic L := by
  apply (cubic_mk L (coordinates_ne L z)).mpr
  by_cases hz : z ∈ L.lattice
  · simp [equation,coordinates,hz]
  simp [equation,coordinates,hz,L.derivWeierstrassP_sq z hz]
  ring

theorem periodic (z : ℂ) (p : L.lattice) : plane L (z+p) = plane L z := by
  have e : z + p.val ∈ L.lattice ↔ z ∈ L.lattice :=
    L.lattice.toAddSubgroup.add_mem_cancel_right p.property
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by simp only [coordinates,e,L.weierstrassP_add_coe,
    L.derivWeierstrassP_add_coe,one_smul]⟩

theorem plane_eq_iff : plane L x = plane L y ↔ y - x ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    by_cases hx : x ∈ L.lattice <;> by_cases hy : y ∈ L.lattice
    · exact sub_mem hy hx
    · have he : a = 0 := by simpa [coordinates,hx,hy] using congrFun ha 0
      simpa [he,coordinates,hx] using congrFun ha 2
    · simpa [coordinates,hx,hy] using congrFun ha 0
    have he : a = 1 := by simpa [coordinates,hx,hy] using congrFun ha 0
    exact separate L hx hy (by simpa [coordinates,hx,hy,he] using (congrFun ha 1).symm)
      (by simpa [coordinates,hx,hy,he] using (congrFun ha 2).symm)
  · intro h
    simpa using (periodic L x ⟨y-x,h⟩).symm

theorem plane_image : range (plane L) = cubic L := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact plane_mem L z
  intro hp
  change equation L p.rep = 0 at hp
  by_cases h : p.rep 0 = 0
  · have ht : p.rep 1 = 0 := by simpa [equation,h] using hp
    refine ⟨0,Eq.symm ?_⟩
    rw [← Projectivization.mk_rep p]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨p.rep 2,by funext i; fin_cases i <;> simp [coordinates,h,ht]⟩
  have hf : (p.rep 2 / p.rep 0)^2 =
      4 * (p.rep 1 / p.rep 0)^3 - L.g₂ * (p.rep 1 / p.rep 0) - L.g₃ := by
    unfold equation at hp
    field_simp
    linear_combination hp
  obtain ⟨z,hz,e,d⟩ := (on_cubic L _ _).mpr hf
  refine ⟨z,Eq.symm ?_⟩
  rw [← Projectivization.mk_rep p]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨p.rep 0,?_⟩
  funext i
  fin_cases i <;> simp [coordinates,hz,e,d] <;> field_simp

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
