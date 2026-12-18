module

public import ANNS.ChapterIII.PrincipalSupport

/-! # ANNS III.2.64. A local prime determines at most one global prime divisor -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

abbrev PrimeSet (R : LocRingSpC) := Weil.Component R

theorem hyper (h : IsComplexManifold R) (P : PrimeSet R) : Hypersurface R P.val :=
  ((Weil.on_manifold h).mp P.property).1

def equation (h : IsComplexManifold R) (P : PrimeSet R) := Family.ofHypersurface (hyper h P)

theorem equation_ne (h : IsComplexManifold R) (P : PrimeSet R) :
    NonvanishingGerms (equation h P) :=
  fun x ↦ (Branches.principal (hyper h P) x).choose_spec.1

theorem equation_span (h : IsComplexManifold R) (P : PrimeSet R) (x : R.space) :
    (vanishing R P.val).atPoint x = Ideal.span {(equation h P).germ x} :=
  (Branches.principal (hyper h P) x).choose_spec.2

theorem equation_zeros (h : IsComplexManifold R) (P : PrimeSet R) :
    zeros (equation h P) = P.val := by
  ext x
  change ¬ IsUnit ((equation h P).germ x) ↔ _
  rw [← Ideal.span_singleton_eq_top,← equation_span,← ne_eq,← (vanishing R P.val).mem_support,
    support_vanishing P.property.1]

def LiesOn (P : PrimeSet R) (p : LocalRing R x) : Prop :=
  (vanishing R P.val).atPoint x ≤ Ideal.span {p}

theorem lies_iff (h : IsComplexManifold R) (P : PrimeSet R) (p : LocalRing R x) :
    LiesOn P p ↔ p ∣ (equation h P).germ x := by
  rw [LiesOn,equation_span h,Ideal.span_singleton_le_span_singleton]

theorem point_mem {P : PrimeSet R} {p : LocalRing R x} (hp : Prime p)
    (hl : LiesOn P p) : x ∈ P.val := by
  rw [← support_vanishing P.property.1,(vanishing R P.val).mem_support]
  exact fun he ↦ hp.not_isUnit (Ideal.span_singleton_eq_top.mp (top_unique (he ▸ hl)))

theorem exists_local_prime (h : IsComplexManifold R) {P : PrimeSet R} (hx : x ∈ P.val) :
    ∃ p : LocalRing R x, Prime p ∧ LiesOn P p := by
  obtain ⟨Q,hq⟩ := has_branch (hyper h P) hx
  obtain ⟨p,hp,he⟩ := Branches.prime_equation (hyper h P) hx hq
  exact ⟨p,hp,(Branches.germ_antitone x hq.2.1).trans he.le⟩

theorem shared_subset (h : IsComplexManifold R) {P Q : PrimeSet R} {p : LocalRing R x}
    (hp : Prime p) (hl : LiesOn P p) (hm : LiesOn Q p) : P.val ⊆ Q.val := by
  rw [← equation_zeros h Q,← exponent_nonzero (hyper h P),
    ← prime_order (hyper h P) P.property.2.1 _ (point_mem hp hl) hp hl]
  exact fun he ↦ emultiplicity_eq_zero.mp he ((lies_iff h Q p).mp hm)

theorem local_unique (h : IsComplexManifold R) {P Q : PrimeSet R} {p : LocalRing R x}
    (hp : Prime p) (hl : LiesOn P p) (hm : LiesOn Q p) : P = Q :=
  Subtype.ext (Subset.antisymm (shared_subset h hp hl hm) (shared_subset h hp hm hl))

theorem prime_eq (h : IsComplexManifold R) {P Q : PrimeSet R} (hs : P.val ⊆ Q.val) :
    P = Q := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  obtain ⟨p,hp,hl⟩ := exists_local_prime h (P := P) hx
  have hv : setGerm R x P.val ≤ setGerm R x Q.val :=
    Branches.set_le.mpr (Eventually.of_forall fun _ ↦ fun hy ↦ hs hy)
  exact local_unique h hp hl ((Branches.germ_antitone x hv).trans hl)

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
