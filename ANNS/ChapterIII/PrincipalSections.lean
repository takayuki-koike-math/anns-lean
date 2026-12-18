module

public import ANNS.ChapterIII.PrincipalNearby
public import ANNS.ChapterIII.DivisionGluing

/-! # ANNS III.2.60. Equality of ideal sheaves on every subopen and comparison of generators -/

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

namespace LocalEquation

open AnalyticGeometry.Codimension

variable {J : DefiningIdeal R} {f g : Sections R.space U}

theorem Generates.support (hf : Generates J f) (p : U) :
    p.val ∈ J.support ↔ R.value p f = 0 := by
  rw [J.mem_support,hf p,ne_eq,Ideal.span_singleton_eq_top]
  exact (R.germValue_eq_zero p.val (germAt R p.property f)).symm

theorem Generates.zeros (ha : AnalyticSubset R A)
    (hf : Generates (vanishing R A) f) (p : U) :
    p.val ∈ A ↔ R.value p f = 0 := by
  simpa only [support_vanishing ha] using hf.support p

theorem Generates.regular (ha : Hypersurface R A)
    (hf : Generates (vanishing R A) f) : Regular R f := by
  intro p
  have := ((corollary_2_5 ha.1).2 p.val).2.1
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro he
  obtain ⟨b,hb,e⟩ := Branches.principal ha p.val
  have h : b ∈ Ideal.span {germAt R p.property f} :=
    (hf p).le (e.ge (Ideal.subset_span (mem_singleton _)))
  exact hb (by simpa [he] using h)

theorem Generates.quotient (hf : Generates J f) (hr : Regular R f) (hg : g ∈ J.onOpen U) :
    ∃! b, g = f * b := by
  apply hr.quotient
  intro p
  exact Ideal.mem_span_singleton.mp ((hf p).le (J.germ_mem p.property hg))

theorem Generates.on_open (hf : Generates J f) (hr : Regular R f) (i : V ≤ U) :
    J.onOpen V = Ideal.span {cut i f} := by
  apply Ideal.ext
  intro b
  rw [Ideal.mem_span_singleton]
  exact ⟨fun hb ↦ ((hf.cut_section i).quotient (hr.cut_section i) hb).exists,
    fun h ↦ Ideal.mem_of_dvd (J.onOpen V) h (hf.cut_section i).mem⟩

theorem Generates.associated (hf : Generates J f) (hr : Regular R f) (hg : Generates J g) :
    Associated f g := by
  obtain ⟨u,hu,_⟩ := hf.quotient hr hg.mem
  have h : f ∈ Ideal.span {g} := by
    have e : ∀ p : U, germAt R p.property g ∣ germAt R p.property f :=
      fun p ↦ Ideal.mem_span_singleton.mp ((hg p).le (J.germ_mem p.property hf.mem))
    have hg' : Regular R g := by
      intro p
      obtain ⟨a,ha⟩ := e p
      have hh := hr p
      rw [ha] at hh
      apply mem_nonZeroDivisors_iff.mpr
      constructor
      · intro z hz
        apply (mem_nonZeroDivisors_iff.mp hh).1 z
        rw [mul_right_comm,hz,zero_mul]
      intro z hz
      apply (mem_nonZeroDivisors_iff.mp hh).2 z
      rw [← mul_assoc,hz,zero_mul]
    exact Ideal.mem_span_singleton.mpr (hg.quotient hg' hf.mem).exists
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp h
  have hc : u * v = 1 := hr.cancel (by rw [← mul_assoc,← hu,← hv,mul_one])
  exact ⟨⟨u,v,hc,(mul_comm _ _).trans hc⟩,hu.symm⟩

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
