module

public import ANNS.ChapterIII.IdealDivisorCorrespondence
public import ANNS.ChapterIII.NonzeroComponents

/-! # ANNS III.2.71. Unit and zero ideals, including the empty base. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open LocalEquation Fractions Twist Along
open scoped nonZeroDivisors

abbrev unitIdeal (R : LocRingSpC) := vanishing R ∅

theorem unit_at (p : R.space) : (unitIdeal R).atPoint p = ⊤ :=
  Branches.germ_bot p

theorem unit_support (R : LocRingSpC) : (unitIdeal R).support = ∅ :=
  support_vanishing (empty_analytic R)

theorem extend_unit (φ : T ⟶ R) : extendIdeal φ (unitIdeal R) = unitIdeal T := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [extended_stalk,unit_at,unit_at,Ideal.map_top]

theorem effective_one (R : LocRingSpC) : Effective (1 : Cartier.Divisor R) :=
  effective_iff.mpr fun x ↦ ⟨1,(positive_one _).trans (map_one (Cartier.value R x)).symm⟩

theorem ideal_one (R : LocRingSpC) : ideal (effective_one R) = unitIdeal R := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [ideal_stalk,unit_at,Ideal.span_singleton_eq_top]
  have he : positive (zero_regular (effective_one R) p) = positive (one_mem (LocalRing R p)⁰) :=
    (effective_at (effective_one R) p).choose_spec.trans
      ((map_one (Cartier.value R p)).trans (positive_one _).symm)
  exact ((same_positive _ _).mp he).isUnit_iff.mpr isUnit_one

theorem unit_invertible (R : LocRingSpC) : Modules.Invertible (unitIdeal R).asModule := by
  rw [← ideal_one]
  exact ideal_rank _

theorem nonzero_stalk (hi : Modules.Invertible I.asModule) (p : R.space) : I.atPoint p ≠ ⊥ := by
  obtain ⟨a,ha,e⟩ := (invertible_iff_local.mp hi).germs p
  rw [e,Ne,Ideal.span_singleton_eq_bot]
  exact nonZeroDivisors.ne_zero ha

theorem zero_not_invertible (f : ProperModification φ) [Nonempty R.space] :
    ¬ Modules.Invertible (extendIdeal φ (DefiningIdeal.zero R)).asModule := by
  obtain ⟨A,h⟩ := f
  obtain ⟨x⟩ := ‹Nonempty R.space›
  obtain ⟨y,_⟩ := h.onto x
  rw [extend_zero]
  exact fun hi ↦ nonzero_stalk hi y (DefiningIdeal.zero_atPoint y)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
