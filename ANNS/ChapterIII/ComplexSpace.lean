module

public import ANNS.ChapterIII.VanishingSubspace
public import ANNS.ChapterIII.ComplexManifold
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # ANNS III.2.29. Complex spaces, their singular points and reducedness -/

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

/-- A quotient model in an open set of a possibly zero-dimensional coordinate space. -/
def QuotientModeledAt (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ (U : Opens R.space), x ∈ U ∧ ∃ (n : ℕ) (V : Opens (H n))
    (J : DefiningIdeal (model V)), J.IsCoherent ∧ Nonempty (R.restrict U ≅ J.object)

structure IsComplexSpace (R : LocRingSpC) : Prop where
  hausdorff : T2Space R.space
  countable : SecondCountableTopology R.space
  chart : ∀ x : R.space, QuotientModeledAt R x

def NonSingularAt (R : LocRingSpC) (x : R.space) : Prop := ∃ n : ℕ, ModeledAt R x n

def SingularAt (R : LocRingSpC) (x : R.space) : Prop := ¬ NonSingularAt R x

def NonSingular (R : LocRingSpC) : Prop := ∀ x : R.space, NonSingularAt R x

def Reduced (R : LocRingSpC) : Prop := ∀ x : R.space, IsReduced (LocalRing R x)

theorem definition_2_29 (R : LocRingSpC) :
    IsComplexSpace R ↔ T2Space R.space ∧ SecondCountableTopology R.space ∧
      ∀ x : R.space, ∃ (U : Opens R.space), x ∈ U ∧ ∃ (n : ℕ) (V : Opens (H n))
        (J : DefiningIdeal (model V)), J.IsCoherent ∧ Nonempty (R.restrict U ≅ J.object) :=
  ⟨fun h ↦ ⟨h.hausdorff,h.countable,h.chart⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩

theorem manifold_iff_nonSingular (h : IsComplexSpace R) :
    IsComplexManifold R ↔ NonSingular R :=
  ⟨fun m ↦ m.chart,fun m ↦ ⟨h.hausdorff,h.countable,m⟩⟩

theorem DefiningIdeal.reduced_iff (J : DefiningIdeal R) :
    Reduced J.object ↔ ∀ p : J.base, (J.atPoint p.val).IsRadical := by
  refine forall_congr' fun p ↦ ?_
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact ⟨fun h ↦ let : IsReduced (J.presheaf.stalk p) := h
                 isReduced_of_injective (J.stalkQuotient p) (J.stalkQuotient p).injective,
    fun h ↦ isReduced_of_injective (J.stalkQuotient p).symm (J.stalkQuotient p).symm.injective⟩

theorem Atlas.vanishing_reduced {X : Type} [TopologicalSpace X] (A : Atlas X) (S : Set X) :
    Reduced (A.vanishing S).object :=
  (A.vanishing S).reduced_iff.mpr fun p ↦ radical_stalk A S p.val

end ANNS.ChapterIII.ComplexGeometry
