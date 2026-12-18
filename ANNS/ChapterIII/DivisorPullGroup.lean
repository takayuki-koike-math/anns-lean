module

public import ANNS.ChapterIII.DivisorPullExistence

/-! # ANNS III.2.70. The group of pullable divisors and functorial arithmetic on its domain -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

theorem IsPull.one (φ : T ⟶ R) : IsPull φ 1 1 := by
  intro y
  rw [map_one,map_one]
  exact Carries.one _

theorem IsPull.mul (H : IsPull φ D F) (K : IsPull φ E G) : IsPull φ (D*E) (F*G) := by
  intro y
  rw [map_mul,map_mul]
  exact (H y).mul (K y)

theorem IsPull.inv (H : IsPull φ D F) : IsPull φ D⁻¹ F⁻¹ := by
  intro y
  rw [map_inv,map_inv]
  exact (H y).inv

theorem IsPull.div (H : IsPull φ D F) (K : IsPull φ E G) : IsPull φ (D/E) (F/G) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact H.mul K.inv

theorem IsPull.pow (H : IsPull φ D F) (n : ℕ) : IsPull φ (D^n) (F^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one φ
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul H

def admissible (φ : T ⟶ R) : Subgroup (Divisor R) where
  carrier := {D | CanPull φ D}
  one_mem' := (IsPull.one φ).canPull
  mul_mem' {D E} h k y := by
    obtain ⟨_,u⟩ := h y
    obtain ⟨_,v⟩ := k y
    rw [map_mul]
    exact ⟨_,u.mul v⟩
  inv_mem' {D} h y := by
    obtain ⟨_,u⟩ := h y
    rw [map_inv]
    exact ⟨_,u.inv⟩

def hom (φ : T ⟶ R) (h : IsComplexSpace R) (k : IsComplexSpace T) :
    admissible φ →* Divisor T where
  toFun D := pull h k D.property
  map_one' := (isPull h k _).unique (IsPull.one φ)
  map_mul' D E := (isPull h k _).unique ((isPull h k D.property).mul (isPull h k E.property))

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
