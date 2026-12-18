module

public import ANNS.ChapterIII.AlongFamily

/-! # ANNS III.2.62. Local division by powers and unit-free comparison of the residual zero set -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

theorem AtLeast.everywhere (h : AtLeast A F k) (ha : AnalyticSubset R A) (y : R.space) :
    F.germ y ∈ (vanishing R A).atPoint y ^ k := by
  by_cases hy : y ∈ A
  · exact h y hy
  rw [(vanishing R A).off_support (by rw [support_vanishing ha]; exact hy),
    ← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  exact Submodule.mem_top

def Represents (F : Family R) (t g : Sections R.space U) (k : ℕ) : Prop :=
  ∀ p : U, Associated (F.germ p.val)
    (germAt R p.property t ^ k * germAt R p.property g)

theorem AtLeast.local_factor (ha : Hypersurface R A) (h : AtLeast A F k) (y : R.space) :
    ∃ U : Opens R.space, y ∈ U ∧ ∃ t g : Sections R.space U,
      Generates (vanishing R A) t ∧ Represents F t g k := by
  obtain ⟨V,hv,t,ht,_⟩ := exists_generator ha y
  obtain ⟨W,hw,f,hf⟩ := F.local_eq y
  have he := h.everywhere ha.2.1 y
  rw [ht ⟨_,hv⟩,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    (hf ⟨_,hw⟩).dvd_iff_dvd_right,← map_pow] at he
  obtain ⟨U,i,j,hu,g,hg⟩ := local_division hv hw he
  refine ⟨U,hu,cut i t,g,ht.cut_section i,fun p ↦ ?_⟩
  rw [map_pow] at hg
  rw [← map_pow,← map_mul,← hg,germ_cut]
  exact hf ⟨_,j p.property⟩

theorem span_product {S : Type} [CommRing S] [IsDomain S] {a b c : S} (ha : a ≠ 0)
    (h : Associated c (a*b)) :
    Ideal.span {a} = Ideal.span {c} ↔ IsUnit b := by
  rw [Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro he
    have hc : Associated (a*1) (a*b) := by simpa only [mul_one] using he.trans h
    exact (hc.of_mul_left (.refl _) ha).isUnit isUnit_one
  rintro ⟨u,rfl⟩
  exact (show Associated a (a * u.val) from ⟨u,rfl⟩).trans h.symm

theorem Represents.mem_exceptional (ha : Hypersurface R A) {t g : Sections R.space U}
    (ht : Generates (vanishing R A) t) (hg : Represents F t g k) (p : U) :
    p.val ∈ exceptional A F k ↔ p.val ∈ A ∧ R.value p g = 0 := by
  let := ((corollary_2_5 ha.1).2 p.val).2.1
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp (ht.regular ha p)
  change _ ∧ _ ↔ _
  rw [ht p,Ideal.span_singleton_pow,ne_eq,span_product (pow_ne_zero k hn) (hg p)]
  exact and_congr_right' (R.germValue_eq_zero _ _).symm

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
