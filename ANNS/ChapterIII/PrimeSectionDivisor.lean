module

public import ANNS.ChapterIII.SinglePrimeDivisor
public import ANNS.ChapterIII.PrincipalQuotient

/-! # ANNS III.2.64. One prime germ on a connected manifold with irreducible zero locus -/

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

open Fractions
open scoped nonZeroDivisors

variable {s : Sections R.space ⊤}

abbrev zerosOf (R : LocRingSpC) (s : Sections R.space ⊤) := zeros (Family.ofSection R s)

theorem mem_zerosOf (s : Sections R.space ⊤) (p : R.space) :
    p ∈ zerosOf R s ↔ R.value (U := ⊤) ⟨p,trivial⟩ s = 0 :=
  (R.germValue_eq_zero _ _).symm

theorem regular_of_prime (h : IsComplexManifold R) [PreconnectedSpace R.space]
    (hp : Prime ((Family.ofSection R s).germ x)) : Regular R s := by
  have hs : s ≠ 0 := by
    intro he
    apply hp.ne_zero
    change R.space.presheaf.germ ⊤ x trivial s = 0
    rw [he,map_zero]
  exact (regular_iff h).mpr fun p ↦ ofSection_ne h hs p.val

theorem zerosOf_prime (h : IsComplexManifold R) (hs : Regular R s)
    (hi : Components.Irreducible R A) (he : A = zerosOf R s) :
    Weil.IsPrimeDivisor R A :=
  (Weil.on_manifold h).mpr ⟨he.symm ▸
    zeros_hypersurface h (Cartier.ne_of_regular (regular_global hs)),hi⟩

theorem divisor_single (h : IsComplexManifold R) (hs : Regular R s)
    (P : PrimeSet R) (he : P.val = zerosOf R s) (hp : Prime ((Family.ofSection R s).germ x)) :
    divisor h (liftUnit hs) = single P := by
  rw [divisor_section]
  exact zeroDivisor_single h _ _ he hp

theorem divisor_pow (h : IsComplexManifold R) (f : (M R ⊤)ˣ) (a : ℕ) :
    divisor h (f^a) = a • divisor h f := by
  exact congrArg Multiplicative.toAdd (map_pow (hom h) f a)

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
