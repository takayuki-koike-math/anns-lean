module

public import ANNS.ChapterIII.WeierstrassPlaneImage

public import ANNS.ChapterIII.FiberEllipticCurve

/-! # ANNS v1.2 p.516. Descent to the complex torus -/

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

abbrev Torus := Curve L.lattice

def project (z : ℂ) : Torus L := QuotientAddGroup.mk z

theorem project_surjective : Function.Surjective (project L) :=
  QuotientAddGroup.mk_surjective

theorem same_class : project L x = project L y ↔ plane L x = plane L y := by
  rw [eq_comm,project,project,QuotientAddGroup.eq_iff_sub_mem,plane_eq_iff]
  rfl

/-- The map of ANNS III.2.177, including its value at the origin. -/
def parametrization : Torus L → P2 :=
  Quotient.lift (plane L) (fun _ _ h ↦ (same_class L).mp (Quotient.sound h))

theorem parametrization_project (z : ℂ) :
    parametrization L (project L z) = plane L z := rfl

theorem param_injective : Function.Injective (parametrization L) := by
  intro p q
  obtain ⟨x,rfl⟩ := project_surjective L p
  obtain ⟨y,rfl⟩ := project_surjective L q
  exact (same_class L).mpr

theorem param_image : range (parametrization L) = cubic L := by
  rw [← plane_image]
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨z,rfl⟩ := project_surjective L q
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨project L z,rfl⟩

theorem param_origin : parametrization L 0 = Projectivization.mk ℂ ![0,0,1]
    (by intro h; simpa using congrFun h 2) := by
  change plane L 0 = _
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by simp [coordinates]⟩

theorem param_affine (hz : z ∉ L.lattice) : parametrization L (project L z) =
    Projectivization.mk ℂ ![1,℘[L] z,℘'[L] z] (by intro h; simpa using congrFun h 0) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by simp [coordinates,hz]⟩

/-- The period pair in the normalization used in the text. -/
def normalized (τ : ℂ) (hτ : 0 < τ.im) : PeriodPair :=
  ⟨1,τ,LinearIndependent.pair_iff.mpr (by
    intro s t h
    have he : t * τ.im = 0 := by simpa using congrArg Complex.im h
    obtain rfl := (mul_eq_zero.mp he).resolve_right hτ.ne'
    exact ⟨by simpa using congrArg Complex.re h,rfl⟩)⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
