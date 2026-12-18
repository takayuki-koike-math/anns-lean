module

public import ANNS.ChapterIII.CartierUnderHom

/-! # ANNS III.2.70. Admissible fractions are stable under products and inverses -/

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

variable {S A' : Type} [CommRing S] [CommRing A'] {φ : S →+* A'}
    {q r : Class S} {v w : Class A'} {a b : S}

theorem Carries.one (φ : S →+* A') : Carries φ 1 1 := by
  have h : φ 1 ∈ A'⁰ := by rw [map_one]; exact one_mem _
  exact ⟨1,1,one_mem _,one_mem _,h,h,by simp,by simp⟩

private theorem ratios {G : Type} [CommGroup G] (a b c d : G) :
    a/b * (c/d) = a*c / (b*d) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem Carries.mul (h : Carries φ q v) (k : Carries φ r w) :
    Carries φ (q*r) (v*w) := by
  obtain ⟨a,b,ha,hb,i,j,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,l,m,rfl,rfl⟩ := k
  refine ⟨a*c,b*d,mul_mem ha hc,mul_mem hb hd,
    by rw [map_mul]; exact mul_mem i l,by rw [map_mul]; exact mul_mem j m,?_,?_⟩
  · rw [positive_mul ha hc,positive_mul hb hd]
    exact (ratios (positive ha) (positive hb) (positive hc) (positive hd)).symm
  · refine Eq.trans ?_ (ratios (positive i) (positive j) (positive l) (positive m)).symm
    rw [← positive_mul i l,← positive_mul j m]
    apply (fraction_compare _ _ _ _).mpr
    rw [map_mul,map_mul]

theorem Carries.inv (h : Carries φ q v) : Carries φ q⁻¹ v⁻¹ := by
  obtain ⟨a,b,ha,hb,i,j,rfl,rfl⟩ := h
  have eq {G : Type} [Group G] (x y : G) : y / x = (x / y)⁻¹ := (inv_div x y).symm
  exact ⟨b,a,hb,ha,j,i,eq (positive ha) (positive hb),eq (positive i) (positive j)⟩

theorem Carries.div (h : Carries φ q v) (k : Carries φ r w) :
    Carries φ (q/r) (v/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul k.inv

theorem Carries.positive_iff (ha : a ∈ S⁰) :
    (∃ v, Carries φ (positive ha) v) ↔ φ a ∈ A'⁰ :=
  ⟨fun ⟨_,k⟩ ↦ k.regular ha,fun h ↦ ⟨_,of_positive ha h⟩⟩

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
