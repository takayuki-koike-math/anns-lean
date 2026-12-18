module

public import ANNS.ChapterIII.AxisAway
public import ANNS.ChapterIII.DimensionExamples
public import ANNS.ChapterIII.ReductionExamples

/-! # ANNS III.2.49. Powers of the second coordinate, their support and reduction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

namespace ThickLine

open Node

def power (k : ℕ) : DefiningIdeal A.object :=
  DefiningIdeal.generated (R := A.object) (fun _ : Fin 1 ↦ coord 1 ^ (k+1))

theorem coherent (k : ℕ) : (power k).IsCoherent :=
  DefiningIdeal.generated_coherent _ A.coherent

theorem modelSpace (k : ℕ) : IsComplexSpace (power k).object :=
  (power k).isComplexSpace A.manifold (coherent k).1

theorem support (k : ℕ) : (power k).support = axis 1 := by
  apply Set.ext
  intro (p : H 2)
  rw [power,DefiningIdeal.generated_support]
  have e : A.object.value (U := ⊤) ⟨p,trivial⟩ (coord 1 ^ (k+1)) = p 1 ^ (k+1) :=
    Atlas.value (A := A) (W := ⊤) (coord 1 ^ (k+1)) ⟨p,trivial⟩
  exact ⟨fun h ↦ eq_zero_of_pow_eq_zero (e.symm.trans (h 0)),fun h _ ↦
    e.trans (by rw [show p 1 = (0:ℂ) from h,zero_pow (Nat.succ_ne_zero _)])⟩

theorem stalk (k : ℕ) (p : H 2) :
    (power k).atPoint p = Ideal.span {parameter p 1 ^ (k+1)} := by
  rw [power,DefiningIdeal.generated_germs,Set.range_const]
  exact congrArg (fun a ↦ Ideal.span {a})
    (map_pow (A.object.space.presheaf.germ ⊤ p trivial).hom (coord 1) (k+1))

theorem radical_eq (k : ℕ) : AnalyticGeometry.radical (power k) = B 1 := by
  rw [← nullstellensatz (example_2_31_i A.manifold) (power k) (coherent k).1,
    support,atlas_vanishing]

def reduction (k : ℕ) : Reduction.object (power k).object ≅ (B 1).object :=
  Reduction.chart (power k) ≪≫ eqToIso (congrArg DefiningIdeal.object (radical_eq k))

end ThickLine

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
