module

public import ANNS.ChapterIII.RestrictPrincipal
public import ANNS.ChapterIII.OpenMeromorphic
public import ANNS.ChapterIII.TransportClass

/-! # ANNS III.2.64. An equation on the image of an open embedding describes exactly the restricted Weil divisor -/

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

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

variable {O : Opens T.space} (hi : ∀ p : R.space, i.val.base p ∈ O)

theorem restrict_criterion (h : IsComplexManifold R) (k : IsComplexManifold T)
    (D : Cartier.Divisor T) (f : (M T O)ˣ) :
    Weil.restrict i (example_2_31_i h) (Cartier.toWeil k D) = divisor h (pullUnit i hi f) ↔
      ∀ x : R.space, Cartier.value T (i.val.base x) D =
        Cartier.classAt T (U := O) ⟨i.val.base x,hi x⟩ f := by
  obtain ⟨P,hp,_⟩ := Cartier.decompose k D
  rw [hp.toWeil_eq k,restrict_pair i h k,divisor,← (pullPair i h P).presents.toWeil_eq h,
    (Cartier.toWeil_injective h).eq_iff,← Cartier.Pair.presents_iff]
  apply forall_congr'
  intro x
  rw [← hp]
  exact Cartier.transport_pair (openStalk i x) (P.regNum _) (P.regDen _)
    (atUnit T (U := O) ⟨i.val.base x,hi x⟩ f)

theorem equation_restrict (h : IsComplexManifold R) (k : IsComplexManifold T)
    {D : Cartier.Divisor T} {f : (M T O)ˣ} (hf : Cartier.Defines D f) :
    divisor h (pullUnit i hi f) = Weil.restrict i (example_2_31_i h) (Cartier.toWeil k D) :=
  ((restrict_criterion i hi h k D f).mpr fun x ↦
    (Cartier.defines_iff.mp hf ⟨i.val.base x,hi x⟩).symm).symm

theorem divisor_restrict (h : IsComplexManifold R) (k : IsComplexManifold T) (f : (M T ⊤)ˣ) :
    divisor h (pullUnit i (O := ⊤) (fun _ ↦ trivial) f) =
      Weil.restrict i (example_2_31_i h) (divisor k f) :=
  equation_restrict i _ h k (show Cartier.Defines (Cartier.principal T ⊤ f) f from rfl)

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
