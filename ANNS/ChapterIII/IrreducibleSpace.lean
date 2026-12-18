module

public import ANNS.ChapterIII.BranchUniqueness
public import ANNS.ChapterIII.ReductionSpace

/-! # ANNS III.2.39. Irreducibility globally and at a point, using the actual reduced local ring -/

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

def GloballyIrreducible (R : LocRingSpC) : Prop :=
  Nonempty R.space ∧ ∀ A B, AnalyticSubset R A → AnalyticSubset R B →
    A ∪ B = Set.univ → A = Set.univ ∨ B = Set.univ

def IrreducibleAt (R : LocRingSpC) (x : R.space) : Prop :=
  Irreducible R x ⊤

theorem prime_iff (h : IsComplexSpace R) (x : R.space) :
    IrreducibleAt R x ↔ (⊥ : Ideal (LocalRing R x)).radical.IsPrime := by
  rw [IrreducibleAt,irreducible_iff h (analytic_top h x),germ_top h]

theorem reduced_iff (h : IsComplexSpace R) (x : R.space) [IsReduced (LocalRing R x)] :
    IrreducibleAt R x ↔ IsDomain (LocalRing R x) := by
  rw [prime_iff h,Ideal.radical_bot_of_isReduced]
  exact ⟨fun _ ↦ IsDomain.of_bot_isPrime _,fun _ ↦ Ideal.isPrime_bot⟩

open Reduction

theorem domain_iff (h : IsComplexSpace R) (x : R.space) :
    IrreducibleAt R x ↔ IsDomain (LocalRing (object R) ((topology R).symm x)) := by
  let e := localRing (R := R) ((topology R).symm x)
  rw [prime_iff h,← Ideal.Quotient.isDomain_iff_prime]
  exact ⟨fun _ ↦ Function.Injective.isDomain e.symm e.symm.injective,
    fun _ ↦ Function.Injective.isDomain e e.injective⟩

theorem reduction_iff (h : IsComplexSpace R) (x : R.space) :
    IrreducibleAt R x ↔ IrreducibleAt (object R) ((topology R).symm x) := by
  have := reduced R ((topology R).symm x)
  exact (domain_iff h x).trans (reduced_iff (complex h) _).symm

theorem definition_2_39 (h : IsComplexSpace R) (x : R.space) :
    (GloballyIrreducible R ↔ Nonempty R.space ∧ ∀ A B,
      IsClosed A → AnalyticSubset R A → IsClosed B → AnalyticSubset R B →
        A ∪ B = Set.univ → A = Set.univ ∨ B = Set.univ) ∧
    (IrreducibleAt R x ↔ Irreducible (object R) ((topology R).symm x) ⊤) ∧
    (IrreducibleAt R x ↔ IsDomain (LocalRing (object R) ((topology R).symm x))) :=
  ⟨⟨fun e ↦ ⟨e.1,fun A B _ ha _ hb ↦ e.2 A B ha hb⟩,
    fun e ↦ ⟨e.1,fun A B ha hb ↦ e.2 A B (analytic_closed ha) ha (analytic_closed hb) hb⟩⟩,
    reduction_iff h x,domain_iff h x⟩

theorem local_branches (h : IsComplexSpace R) (x : R.space) :
    {Q | Component R x ⊤ Q} = zeroGerm h '' minimalPrimes (LocalRing R x) := by
  rw [component_set h (analytic_top h x),germ_top h,Ideal.radical_minimalPrimes]

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
