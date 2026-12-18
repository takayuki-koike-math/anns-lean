module

public import ANNS.ChapterIII.PrimeGerm
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # ANNS III.2.39. Maximal irreducible subgerms correspond to minimal primes over the ideal -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

def Component (R : LocRingSpC) (x : R.space) (P Q : SetGerm R x) : Prop :=
  Irreducible R x Q ∧ Q ≤ P ∧
    ∀ Z, Irreducible R x Z → Z ≤ P → Q ≤ Z → Z ≤ Q

theorem minimal_iff (h : IsComplexSpace R) (hp : Analytic R x P) (hq : Analytic R x Q) :
    germIdeal R x Q ∈ (germIdeal R x P).minimalPrimes ↔ Component R x P Q := by
  constructor
  · intro hm
    refine ⟨of_prime h hq hm.1.1,(reverse h hp).mpr hm.1.2,?_⟩
    intro Z hz he hy
    exact (reverse h hq).mpr (hm.2 ⟨hz.prime h,germ_antitone _ he⟩ (germ_antitone _ hy))
  rintro ⟨hi,he,hmax⟩
  refine ⟨⟨hi.prime h,germ_antitone _ he⟩,?_⟩
  intro I hI hl
  have hIp : I.IsPrime := hI.1
  have e : germIdeal R x (zeroGerm h I) = I := (theorem_2_37 h I).trans hIp.radical
  have hsub : zeroGerm h I ≤ P := (reverse h hp).mpr (hI.2.trans_eq e.symm)
  exact (germ_antitone _ (hmax _ (irreducible_prime h hIp) hsub
    ((le_zero h _ _).mpr hl))).trans_eq e

theorem minimal_component (h : IsComplexSpace R) (hp : Analytic R x P)
    (hi : I ∈ (germIdeal R x P).minimalPrimes) : Component R x P (zeroGerm h I) := by
  rw [← minimal_iff h hp (zero_analytic _ _),theorem_2_37,hi.1.1.radical]
  exact hi

theorem component_set (h : IsComplexSpace R) (hp : Analytic R x P) :
    {Q | Component R x P Q} = zeroGerm h '' (germIdeal R x P).minimalPrimes := by
  ext Q
  constructor
  · intro hq
    exact ⟨germIdeal R x Q,(minimal_iff h hp hq.1.1).mpr hq,zero_germ_inverse h hq.1.1⟩
  rintro ⟨I,hi,rfl⟩
  exact minimal_component h hp hi

theorem finite_components (h : IsComplexSpace R) (hp : Analytic R x P) :
    {Q | Component R x P Q}.Finite := by
  let := h.noetherian x
  rw [component_set h hp]
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
