module

public import ANNS.ChapterIII.JointGraphBounds
public import ANNS.ChapterIII.DistributionalDolbeault

/-! # ANNS III.2.107. Joint approximation and the defect criterion of I.8.63 -/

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


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

/-- Joint graph approximation of the weak derivative and the weak formal adjoint. -/
def Core (p q : ℕ) : Prop :=
  Joint (dolbeaultPair g h p q) (dolbeaultPair g h p (q+1))

/-- The weak shifted Laplace equation in the middle degree. -/
def NoShift (p q : ℕ) : Prop :=
  NoDefect (embed g h p (q+1)) ((dolbeaultPair g h p (q+1)).laplace
    (dolbeaultPair g h p q).dual)

theorem core_of_shift (hr : NoShift g h p q) : Core g h p q :=
  joint_from_defect (dolbeaultPair g h p q) (dolbeaultPair g h p (q+1))
    (embed_dense g h _ _) (embed_dense g h _ _) rfl hr

theorem adjoint_of_shift (hr : NoShift g h p q) :
    (dolbeault g h p (q+1)).adjoint = (dolbeaultPair g h p (q+1)).dual.maximal :=
  (dolbeaultPair g h p (q+1)).single_adjoint (dolbeaultPair g h p q).dual
    (embed_dense g h _ _) (embed_dense g h _ _) testD_square hr

theorem core_estimate (hd : Core g h p q) (L : L2Forms g h p (q+1) → ℝ) (hL : Continuous L)
    (C : ℝ) (he : ∀ a, L (embed g h p (q+1) a) ≤ C *
      (‖embed g h p (q+2) (testD P p (q+1) a)‖ ^ 2 + ‖embed g h p q (testB g h p q a)‖ ^ 2))
    (u : (dolbeault g h p q).adjoint.domain) (hu : u.val ∈ (dolbeault g h p (q+1)).ker) :
    L u.val ≤ C * ‖(dolbeault g h p q).adjoint u‖ ^ 2 :=
  pass_to_kernel (dolbeaultPair g h p q) (dolbeaultPair g h p (q+1))
    (embed_dense g h _ _) (embed_dense g h _ _) (embed_dense g h _ _) hd L hL C he u hu

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
