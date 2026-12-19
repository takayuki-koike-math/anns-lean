module

public import ANNS.ChapterIII.NormalKahlerBrackets

/-! # ANNS III.2.106. Pointwise Kähler identities in a general holomorphic bundle frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


variable {g : BaseMetric U}
local notation "S₁" => Natural.star.column g r
local notation "B₁" => Natural.down.column g r
local notation "D₂" => WithFrame.component U r Side.anti

theorem normal_hol (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    {Γ : Square U r} (hΓ : Typed 1 0 Γ) (u : Column U r) (i : Fin r) :
    evaluate U 0 (B₁ (holOp Γ u) i) - evaluate U 0 (holOp Γ (B₁ u) i) =
      I • evaluate U 0 (S₁ (holOp Γ (S₁ u)) i) := by
  have ht := normal_dolbeault h hg .hol (u i)
  have hm (j : Fin r) := normal_connection_term h hg (hΓ i j) (u j)
  simp only [Natural.column_apply,holOp_apply,Pi.add_apply,component_apply,
    Matrix.mulVec,dotProduct,map_add,map_sum,smul_add,Finset.smul_sum]
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  exact congrArg₂ (· + ·) ht (Finset.sum_congr rfl fun j _ ↦ hm j)

theorem normal_anti (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (u : Column U r) (i : Fin r) :
    evaluate U 0 (B₁ (D₂ u) i) - evaluate U 0 (D₂ (B₁ u) i) =
      (-I) • evaluate U 0 (S₁ (D₂ (S₁ u)) i) :=
  normal_dolbeault h hg .anti (u i)

end ANNS.ChapterIII.Bidegree.FiberHodge
