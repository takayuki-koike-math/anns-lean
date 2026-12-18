module

public import ANNS.ChapterIII.CartierClasses

/-! # ANNS III.2.70. Pulling back a Cartier class under a ring map where its fraction is admissible -/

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

/-- Graph of the partial pullback. Only the entries of one presentation
must remain regular. There is no map of the two total quotient rings assumed. -/
def Carries (φ : S →+* A') (q : Class S) (v : Class A') : Prop :=
  ∃ (a b : S) (ha : a ∈ S⁰) (hb : b ∈ S⁰) (h : φ a ∈ A'⁰) (k : φ b ∈ A'⁰),
    positive ha / positive hb = q ∧ positive h / positive k = v

theorem positive_one (S : Type) [CommRing S] : positive (one_mem S⁰) = 1 := by
  rw [positive]
  have he : unitOf (one_mem S⁰) = (1 : (FractionRing S)ˣ) := Units.ext (map_one (embed S))
  rw [he,map_one]

theorem Carries.unique (hq : Carries φ q v) (hr : Carries φ q w) : v = w := by
  obtain ⟨a,b,ha,hb,h,k,rfl,rfl⟩ := hq
  obtain ⟨c,d,hc,hd,l,m,he,rfl⟩ := hr
  apply (fraction_compare h k l m).mpr
  have he' := ((fraction_compare ha hb hc hd).mp he.symm).map φ
  simpa only [map_mul] using he'

theorem Carries.of_positive (ha : a ∈ S⁰) (h : φ a ∈ A'⁰) :
    Carries φ (positive ha) (positive h) := by
  refine ⟨a,1,ha,one_mem _,h,by rw [map_one]; exact one_mem _,?_,?_⟩
  · rw [positive_one,div_one]
  · have he : positive (a := φ 1) (by rw [map_one]; exact one_mem _) = 1 :=
      (same_positive _ (one_mem A'⁰)).mpr (by rw [map_one]) |>.trans
        (positive_one A')
    rw [he,div_one]

theorem Carries.regular (ha : a ∈ S⁰) (he : Carries φ (positive ha) v) :
    φ a ∈ A'⁰ := by
  obtain ⟨b,c,hb,hc,h,k,hq,_⟩ := he
  have hs : Associated b (a*c) := by
    apply (same_positive hb (mul_mem ha hc)).mp
    rw [positive_mul ha hc]
    exact div_eq_iff_eq_mul.mp hq
  obtain ⟨u,hu⟩ := hs.map φ
  rw [map_mul] at hu
  exact (mul_mem_nonZeroDivisors.mp (hu ▸ mul_mem h u.isUnit.mem_nonZeroDivisors)).1

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
