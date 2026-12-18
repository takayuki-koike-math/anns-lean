module

public import ANNS.ChapterIII.InvertibleStalk

/-! # ANNS III.2.71. Regular generators of an invertible ideal, up to a unit. -/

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

theorem assoc_of_regular {B : Type} [CommRing B] {a b : B} (ha : a ∈ B⁰)
    (he : Ideal.span {a} = Ideal.span {b}) : Associated a b := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_le_span_singleton.mp he.ge
  obtain ⟨v,hv⟩ := Ideal.span_singleton_le_span_singleton.mp he.le
  have h : u * v = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp ha).1
    rw [mul_sub,← mul_assoc,← hu,← hv,mul_one,sub_self]
  exact ⟨⟨u,v,h,(mul_comm _ _).trans h⟩,hu.symm⟩

def LocallyPrincipal (I : DefiningIdeal R) : Prop :=
  ∀ p : R.space, ∃ U : Opens R.space, p ∈ U ∧ ∃ s : Sections R.space U,
    Regular R s ∧ Generates I s

theorem LocallyPrincipal.germs (hl : LocallyPrincipal I) :
    ∀ x : R.space, ∃ z : LocalRing R x, z ∈ (LocalRing R x)⁰ ∧ I.atPoint x = Ideal.span {z} := by
  intro p
  obtain ⟨U,hp,s,hs,he⟩ := hl p
  exact ⟨_,hs ⟨p,hp⟩,he ⟨p,hp⟩⟩

theorem LocallyPrincipal.family (hl : LocallyPrincipal I) :
    ∃ F : Family R, RegularFamily F ∧ ∀ x, I.atPoint x = Ideal.span {F.germ x} := by
  choose z hz he using hl.germs
  have h : ∀ x, ∃ (U : Opens R.space), x ∈ U ∧ ∃ s : Sections R.space U,
      ∀ p : U, Associated (z p.val) (germAt R p.property s) := by
    intro x
    obtain ⟨U,hx,s,_,hs⟩ := hl x
    exact ⟨U,hx,s,fun p ↦ assoc_of_regular (hz _) ((he p.val).symm.trans (hs p))⟩
  exact ⟨⟨z,h⟩,hz,he⟩

theorem LocallyPrincipal.of_invertible (h : Modules.Invertible I.asModule) :
    LocallyPrincipal I := IdealFrame.local_generator h

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
