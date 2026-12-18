module

public import ANNS.ChapterIII.GenericOrder

/-! # ANNS III.2.62. Actual division on a coordinate neighbourhood with residual not identically zero -/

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

variable {f : Sections R.space ⊤} {t g : Sections R.space U}

theorem section_rep (h : cut le_top f = t ^ k * g) :
    Represents (Family.ofSection R f) t g k := by
  intro y
  have he := congrArg (germAt R y.property) h
  rw [LocalEquation.germ_cut,map_mul,map_pow] at he
  exact he ▸ Associated.refl _

theorem section_division (ha : Hypersurface R A)
    (ht : Generates (vanishing R A) t) (he : (k : ℕ∞) ≤ ord R A f) :
    ∃! g, cut le_top f = t ^ k * g := by
  have hr : Regular R (t ^ k) := by
    intro y
    rw [map_pow]
    exact pow_mem (ht.regular ha y) k
  apply hr.quotient
  intro y
  have h := (le_exponent.mp he).everywhere ha.2.1 y.val
  rw [ht y,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  rw [LocalEquation.germ_cut,map_pow]
  exact h

theorem witness (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (hu : (A ∩ U).Nonempty) (ht : Generates (vanishing R A) t)
    (he : ord R A f = k) (hg : cut le_top f = t ^ k * g) :
    ∃ y : U, y.val ∈ A ∧ R.value y g ≠ 0 := by
  obtain ⟨p,hp,hU⟩ := hu
  have hd := exceptional_dense ha hi he
  obtain ⟨y,hy,ha',hn⟩ := mem_closure_iff_nhds.mp (hd.ge hp) U (U.isOpen.mem_nhds hU)
  exact ⟨⟨y,hy⟩,ha',fun hz ↦ hn (((section_rep hg).mem_exceptional ha ht _).mpr ⟨ha',hz⟩)⟩

theorem section_exponent (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (hu : (A ∩ U).Nonempty) (ht : Generates (vanishing R A) t) :
    ord R A f = k ↔ ∃ g, cut le_top f = t ^ k * g ∧ ∃ y : U, y.val ∈ A ∧ R.value y g ≠ 0 := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := (section_division ha ht he.ge).exists
    exact ⟨g,hg,witness ha hi hu ht he hg⟩
  rintro ⟨g,hg,y,hy,hn⟩
  let := ((corollary_2_5 ha.1).2 y.val).2.1
  let a := germAt R y.property t
  let b := germAt R y.property g
  have hb : IsUnit b := by
    by_contra hz
    exact hn ((R.germValue_eq_zero _ _).mpr hz)
  have h0 := mem_nonZeroDivisors_iff_ne_zero.mp (ht.regular ha y)
  rw [ord,← equation_order ha hi _ ht y hy,emult_associated a (section_rep hg y)]
  apply emultiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero k h0)]
  exact fun h ↦ generator_nonunit ha.2.1 hy (ht y) (isUnit_of_dvd_unit h hb)

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
