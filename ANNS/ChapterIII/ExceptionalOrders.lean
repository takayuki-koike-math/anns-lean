module

public import ANNS.ChapterIII.ResidualEquation

/-! # ANNS III.2.62. The canonical analytic exceptional set for an exponent bound -/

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

theorem exceptional_analytic (ha : Hypersurface R A) (h : AtLeast A F k) :
    AnalyticSubset R (exceptional A F k) := by
  intro x
  obtain ⟨U,hx,t,g,ht,hg⟩ := h.local_factor ha x
  refine ⟨U,hx,2,![t,g],fun y ↦ ?_⟩
  rw [hg.mem_exceptional ha ht,ht.zeros ha.2.1]
  simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem generator_nonunit (ha : AnalyticSubset R A) (hx : x ∈ A)
    {a : LocalRing R x} (he : (vanishing R A).atPoint x = Ideal.span {a}) :
    ¬ IsUnit a := by
  rw [← Ideal.span_singleton_eq_top,← he]
  exact (vanishing R A).mem_support.mp ((support_vanishing ha).ge hx)

theorem AtLeast.next (ha : Hypersurface R A) (h : AtLeast A F k) :
    AtLeast A F (k+1) ↔ A ⊆ exceptional A F k := by
  constructor
  · intro h' x hx
    let := ((corollary_2_5 ha.1).2 x).2.1
    obtain ⟨a,hn,he⟩ := Branches.principal ha x
    refine ⟨hx,fun eq ↦ generator_nonunit ha.2.1 hx he ?_⟩
    have hle : (vanishing R A).atPoint x ^ k ≤ (vanishing R A).atPoint x ^ (k+1) :=
      eq.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr (h' x hx)
    rw [he,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton,pow_succ] at hle
    obtain ⟨b,hb⟩ := hle
    rw [mul_assoc] at hb
    exact isUnit_of_mul_isUnit_left (show IsUnit (a*b) from (mul_left_cancel₀ (pow_ne_zero k hn)
      (hb.symm.trans (mul_one _).symm)) ▸ isUnit_one)
  intro hs x hx
  obtain ⟨U,hu,t,g,ht,hg⟩ := h.local_factor ha x
  let p : U := ⟨_,hu⟩
  have he : g ∈ (vanishing R A).onOpen U :=
    (vanishing_iff g).mpr fun y hy ↦ ((hg.mem_exceptional ha ht y).mp (hs hy)).2
  obtain ⟨b,hb⟩ := (ht.quotient (ht.regular ha) he).exists
  rw [ht p,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    (hg p).dvd_iff_dvd_right,hb,map_mul,pow_succ,← mul_assoc]
  exact dvd_mul_right _ _

theorem exceptional_dense (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (he : exponent A F = k) :
    closure (A \ exceptional A F k) = A := by
  have h := le_exponent.mp he.ge
  refine hi.dense (example_2_31_i ha.1) ha.2.1 (exceptional_analytic ha h) fun hs ↦ ?_
  exact lt_irrefl _ ((next_iff.mp (le_exponent.mpr ((h.next ha).mpr hs))).trans_eq he)

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
