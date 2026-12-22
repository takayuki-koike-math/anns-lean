module

public import ANNS.ChapterIII.L2SectionNorm
public import ANNS.ChapterIII.L2RepresentativeSub

/-! # ANNS III.2.107–108. Realization by almost everywhere classes of sections -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

theorem represents_eq_iff (hf : Represents g h u f) (hw : Represents g h v w) :
    u = v ↔ ∀ᵐ x ∂dV g, f x = w x := by
  obtain ⟨hi,he⟩ := Represents.square g h (Represents.sub g h hf hw)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi)
  rw [he] at hz
  simpa only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,EventuallyEq,Pi.zero_apply] using hz

/-- A choice of pointwise version. The choice is immaterial in all integrals. -/
def sectionOf (u : L2Forms g h p q) : (x : X) → Fibre g h p q x := (exists_rep g h u).choose

theorem sectionOf_rep (u : L2Forms g h p q) :
    Represents g h u (sectionOf g h u) := (exists_rep g h u).choose_spec

theorem sectionOf_test (a : Tests P p q) :
    ∀ᵐ x ∂dV g, sectionOf g h (embed g h p q a) x = atFibre g h p q x a :=
  (represents_eq_iff g h (sectionOf_rep g h _) (represents_test g h a)).mp rfl

theorem formula_l2 (u v : L2Forms g h p q) :
    (∫ x,⟪sectionOf g h u x,sectionOf g h v x⟫_ℂ ∂dV g) = ⟪u,v⟫_ℂ :=
  (Represents.pair g h (sectionOf_rep g h _) (sectionOf_rep g h _)).2

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
