module

public import ANNS.ChapterIII.FiniteLocalRing
public import ANNS.ChapterIII.FibreKernels

/-! # ANNS III.2.54. Krull dimension of a finite source stalk as a quotient dimension -/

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

namespace FiniteDimension

open Dimension
open Atlas.Ramification (FiniteMap)
open Oka.Transfer (pre pre_le Fiber FiniteOver)
open scoped ENat

variable (f : R ⟶ T) {Y : Opens T.space} {y : T.space}

theorem finite_quotient {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (h : φ.Finite) : ringKrullDim B = ringKrullDim (A ⧸ RingHom.ker φ) := by
  have he : φ.kerLift.Finite :=
    RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker φ)) h
  exact Parametrization.finite_dimension _ φ.kerLift_injective he

theorem local_dimension (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : FiniteMap f) (x : R.space) (hx : f.val.base x = y) :
    localDim R x = ringKrullDim (LocalRing T y ⧸ RingHom.ker (stalk f x hx)) := by
  subst y
  exact finite_quotient (localMap f x) (finite_local f h kT hf x)

theorem pointwise (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : FiniteMap f) (x : R.space) :
    localDim R x ≤ localDim T (f.val.base x) := by
  rw [local_dimension f h kT hf x rfl]
  exact ringKrullDim_quotient_le _

theorem dim_le (h : IsComplexSpace R) (kT : IsComplexSpace T) (hf : FiniteMap f) :
    dim R ≤ dim T :=
  iSup_le fun x ↦ (pointwise f h kT hf x).trans (local_le T _)

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
