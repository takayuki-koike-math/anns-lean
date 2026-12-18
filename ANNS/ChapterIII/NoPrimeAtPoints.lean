module

public import ANNS.ChapterIII.FiniteExceptionalSets
public import ANNS.ChapterIII.PrimeDivisor

/-! # ANNS III.2.70. Finite sets in pure dimension at least two contain no prime divisors. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension


def Small (R : LocRingSpC) (A : Set R.space) : Prop := ∀ P : Weil.Component R, ¬ P.val ⊆ A

theorem point_dimension (R : LocRingSpC) (x : R.space) :
    ofGerm R x (setGerm R x {x}) = (0 : ℕ) := by
  rw [ofGerm,point_ideal,Nat.cast_zero]
  exact ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field _).toIsField

theorem irred_finite (h : IsComplexSpace R) (hi : Components.Irreducible R A)
    (ha : A.Finite) (hx : x ∈ A) : A = {x} := by
  have hs : A ⊆ {x} ∪ (A \ {x}) := by
    intro y hy
    by_cases e : y = x
    · exact Or.inl e
    exact Or.inr ⟨hy,e⟩
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
  exact (hi.2 _ _ (one_analytic h x) (finite_analytic h (ha.sdiff (t := {x}))) hs).resolve_right
    fun e ↦ (e hx).2 rfl

theorem finite_small (h : IsComplexSpace R) (hd : PureDim R (n+2)) (ha : A.Finite) :
    Small R A := by
  intro P hp
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  have e := irred_finite h P.property.2.1 (ha.subset hp) hx
  have hc := P.property.2.2 x hx
  rw [e,Codimension.atPoint_eq (Dimension.smooth (hd x)) (point_dimension R x)] at hc
  omega

theorem surface_small (h : IsComplexManifold R) (hd : PureDim R 2) (ha : A.Finite) :
    Small R A :=
  finite_small (n := 0) (example_2_31_i h) hd ha

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
