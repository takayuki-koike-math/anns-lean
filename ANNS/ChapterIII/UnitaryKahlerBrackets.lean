module

public import ANNS.ChapterIII.UnitaryFlatCurvature
public import ANNS.ChapterIII.NakanoIdentity
public import ANNS.ChapterIII.FourKahlerIdentities

/-! # ANNS III.2.124. Mixed anticommutators and equality of the two Dolbeault Laplacians -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)

/-- If A squares to zero it anticommutes with [B,A], including the
normalizing coefficient in the two lower Kähler identities. -/
theorem odd_bracket {L : Type} [Ring L] [Algebra ℂ L]
    (A B C : L) (z : ℂ) (hz : z ≠ 0) (hs : A * A = 0) (e : B*A - A*B = z • C) :
    A*C + C*A = 0 := by
  apply smul_right_injective L hz
  dsimp only
  rw [smul_zero, smul_add, ← mul_smul_comm, ← smul_mul_assoc,← e,
    mul_sub,sub_mul,← mul_assoc A A, mul_assoc B A A,hs,
    zero_mul,mul_zero,mul_assoc A B A]
  abel

theorem hol_antiDag (hg : g.Kahler) (U : Opens X) :
    hol h U * antiDag g h U + antiDag g h U * hol h U = 0 :=
  odd_bracket (hol h U) (lowerE g P U) (antiDag g h U) Complex.I Complex.I_ne_zero (hol_square h U) (lower_hol g h hg U)

include h in
theorem anti_holDag (hg : g.Kahler) (U : Opens X) :
    anti P U * holDag g P U + holDag g P U * anti P U = 0 :=
  odd_bracket (anti P U) (lowerE g P U) (holDag g P U) (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    (anti_square P U) (lower_anti g h hg U)

theorem hol_anti (U : Opens X) :
    hol u.metric U * anti P U + anti P U * hol u.metric U = 0 :=
  (curvature_bracket u.metric U).symm.trans (u.wedge_zero U)

theorem flat_boxes (hg : g.Kahler) (U : Opens X) :
    box g u.metric U = boxPrime g u.metric U := by
  rw [formula_177 g u.metric hg,nakano,u.wedge_zero,smul_zero,zero_mul,mul_zero]
  change boxPrime g u.metric U + ((0 : Module.End ℂ (P.MixedForm U)) - 0) = _
  abel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
