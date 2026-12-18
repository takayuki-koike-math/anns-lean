module

public import ANNS.ChapterIII.ExceptionalOrders
public import ANNS.ChapterIII.DenseDivision

/-! # ANNS III.2.62. The maximally divided residual germ is coprime to the full reduced equation -/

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

theorem coprime_of_cancel {S : Type} [CommRing S] [IsDomain S] {a b : S} (ha : a ≠ 0)
    (h : ∀ c, a ∣ c*b → a ∣ c) : IsRelPrime a b := by
  rintro d ⟨c,hc⟩ ⟨f,hf⟩
  have hd : a ∣ c*b := by
    rw [hf,← mul_assoc,mul_comm c,← hc]
    exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := h c hd
  have he : a * (d*t) = a * 1 := by rw [← mul_assoc,mul_comm a d,mul_assoc,← ht,← hc,mul_one]
  have hn := mul_left_cancel₀ ha he
  exact isUnit_of_mul_isUnit_left (show IsUnit (d*t) by rw [hn];exact isUnit_one)

theorem Represents.coprime (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (he : exponent A F = k) {t g : Sections R.space U}
    (ht : Generates (vanishing R A) t) (hg : Represents F t g k) (p : U) :
    IsRelPrime (germAt R p.property t) (germAt R p.property g) := by
  let := ((corollary_2_5 ha.1).2 p.val).2.1
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp (ht.regular ha p)
  apply coprime_of_cancel hn
  intro c hc
  rw [← Ideal.mem_span_singleton,← ht p] at hc ⊢
  refine cancel_dense (example_2_31_i ha.1) (exceptional_dense ha hi he) p.property ?_ hc
  exact fun y hy hz ↦ hy.2 ((hg.mem_exceptional ha ht y).mpr ⟨hy.1,hz⟩)

theorem generator_squarefree (ha : Hypersurface R A) {a : LocalRing R x}
    (ht : (vanishing R A).atPoint x = Ideal.span {a}) : Squarefree a := by
  let := ((corollary_2_5 ha.1).2 x).2.1
  obtain ⟨t,tn,te⟩ := Branches.principal ha x
  have hn : a ≠ 0 := by
    intro hz
    have h : t ∈ Ideal.span {a} := (te.symm.trans ht) ▸ Ideal.subset_span (mem_singleton t)
    rw [hz,Ideal.mem_span_singleton,zero_dvd_iff] at h
    exact tn h
  apply IsRadical.squarefree hn
  intro n b hb
  rw [← Ideal.mem_span_singleton,← ht] at hb ⊢
  exact (vanishing_radical R A x) ⟨n,hb⟩

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
