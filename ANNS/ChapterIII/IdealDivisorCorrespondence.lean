module

public import ANNS.ChapterIII.InvertibleFamily

/-! # ANNS III.2.71. Effective Cartier divisors and invertible ideal sheaves correspond, without reducedness. -/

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

theorem span_family {F : Family R} (h : RegularFamily F) (x : R.space) :
    (ideal (effective_family h)).atPoint x = Ideal.span {F.germ x} := by
  rw [ideal_stalk]
  apply span_eq
  exact (same_positive (zero_regular (effective_family h) x) (h x)).mp
    (effective_at (effective_family h) x).choose_spec

theorem unique_cartier {D E : Cartier.Divisor R} (hD : Effective D) (hE : Effective E)
    (e : ideal hD = ideal hE) : D = E := by
  apply Cartier.ext
  intro p
  have he := congrArg (fun I : DefiningIdeal R ↦ I.atPoint p) e
  rw [ideal_stalk,ideal_stalk] at he
  exact (effective_at hD p).choose_spec.symm.trans
    (((same_positive (zero_regular hD p) (zero_regular hE p)).mpr
      (assoc_of_regular (zero_regular hD p) he)).trans (effective_at hE p).choose_spec)

theorem LocallyPrincipal.cartier (hl : LocallyPrincipal I) :
    ∃ D : Cartier.Divisor R, ∃ hD : Effective D, I = ideal hD := by
  obtain ⟨F,h,he⟩ := hl.family
  refine ⟨_,effective_family h,?_⟩
  apply DefiningIdeal.ext_stalk
  exact fun p ↦ (he p).trans (span_family h p).symm

theorem invertible_iff_local :
    Modules.Invertible I.asModule ↔ LocallyPrincipal I := by
  refine ⟨LocallyPrincipal.of_invertible,fun h ↦ ?_⟩
  obtain ⟨D,hD,rfl⟩ := h.cartier
  exact ideal_rank hD

theorem invertible_iff_cartier : Modules.Invertible I.asModule ↔
    ∃! D : Cartier.Divisor R, ∃ hD : Effective D, I = ideal hD := by
  constructor
  · intro h
    obtain ⟨D,hD,he⟩ := (invertible_iff_local.mp h).cartier
    refine ⟨D,⟨hD,he⟩,?_⟩
    rintro E ⟨hE,he'⟩
    exact unique_cartier hE hD (he'.symm.trans he)
  intro h
  obtain ⟨D,hD,rfl⟩ := h.exists
  exact ideal_rank hD

abbrev EffectiveDivisors (R : LocRingSpC) := {D : Cartier.Divisor R // Effective D}
abbrev InvertibleIdeals (R : LocRingSpC) :=
  {I : DefiningIdeal R // Modules.Invertible I.asModule}

def correspondence (R : LocRingSpC) : EffectiveDivisors R ≃ InvertibleIdeals R :=
  Equiv.ofBijective (fun D ↦ ⟨ideal D.property,ideal_rank D.property⟩) (by
    constructor
    · exact fun D E he ↦ Subtype.ext (unique_cartier D.property E.property (congrArg Subtype.val he))
    intro J
    obtain ⟨D,hD,he⟩ := (invertible_iff_cartier.mp J.property).exists
    exact ⟨⟨D,hD⟩,Subtype.ext he.symm⟩)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
