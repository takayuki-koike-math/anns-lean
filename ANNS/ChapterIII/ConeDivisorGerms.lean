module

public import ANNS.ChapterIII.ConeCoordinates

/-! # ANNS III.2.68. The reduced axis on the punctured cone and the germ of the doubled equation -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem regular_germ (p : X.space) (i : Fin 3) : germ p i ∈ (LocalRing X p)⁰ := by
  obtain ⟨w,rfl⟩ := onto p
  let := domain (π w)
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  have he := (congrArg (sharp coverMap w) hz).trans (map_zero _)
  fin_cases i
  · exact nonZeroDivisors.ne_zero (pow_mem (param_regular w 0) 2) ((x_sq w).symm.trans he)
  · exact nonZeroDivisors.ne_zero (pow_mem (param_regular w 1) 2) ((y_sq w).symm.trans he)
  · exact nonZeroDivisors.ne_zero (mul_mem (param_regular w 0) (param_regular w 1))
      ((z_mul w).symm.trans he)

theorem regular_coordinate (i : Fin 3) : Regular X (coordinate i) :=
  fun p ↦ regular_germ p.val i

theorem germ_relation (p : X.space) : germ p 0 * germ p 1 = germ p 2 ^ 2 := by
  obtain ⟨w,rfl⟩ := onto p
  apply stalk_inj
  rw [map_mul,map_pow,x_sq,y_sq,z_mul,mul_pow]

theorem unit_class {S : Type} [CommRing S] {a : S} (ha : a ∈ S⁰) (hu : IsUnit a) :
    positive ha = 1 :=
  ((same_positive ha (one_mem S⁰)).mpr (associated_one_iff_isUnit.mpr hu)).trans
    (positive_one S)

/-- The local equation z on D and the unit equation off D. Only used at smooth points. -/
def transverse (p : X.space) : Fiber X p :=
  if p ∈ line then positive (regular_germ p 2) else 1

theorem away (p : X.space) (hp : p ∉ line) : transverse p = 1 := ite_eq_right hp

theorem along (p : X.space) (hp : p ∈ line) : transverse p = positive (regular_germ p 2) :=
  ite_eq_left hp

theorem y_unit (p : X.space) (hp : p ∈ line) (hv : p ≠ vertex) : IsUnit (germ p 1) :=
  unit_coordinate p 1 ((cover p hv).resolve_left fun h ↦ h hp.1)

theorem doubled (p : X.space) (hp : p ≠ vertex) :
    positive (regular_germ p 0) = transverse p ^ 2 := by
  by_cases hd : p ∈ line
  · rw [along p hd,pow_two]
    have he := pos_eq (mul_mem (regular_germ p 0) (regular_germ p 1))
      (mul_mem (regular_germ p 2) (regular_germ p 2))
      ((germ_relation p).trans (pow_two _))
    rw [positive_mul (regular_germ p 0) (regular_germ p 1),
      positive_mul (regular_germ p 2) (regular_germ p 2),
      unit_class _ (y_unit p hd hp)] at he
    exact (mul_one (positive (regular_germ p 0))).symm.trans he
  rw [away p hd,one_pow]
  exact unit_class _ (unit_coordinate p 0 (mt (on_line p).mpr hd))

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
