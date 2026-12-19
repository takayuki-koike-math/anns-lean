module

public import ANNS.ChapterIII.NormalKahlerBrackets
public import ANNS.ChapterIII.OmegaPower

/-! # ANNS III.2.126. The raising operator commutes with the Dolbeault differential at normal centres -/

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
theorem fundamental_commutes (A : Mat n) (s : Side) (i : Fin n) :
    Commute (ppForm singleRow A) (basisGen s i) := by
  rw [omega_rows]
  show _ * _ = _ * _
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    ((two_commutes s (e j) (A.row j) (Pi.single i 1)).smul_left I).eq

theorem normal_raise (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (s : Side) (v : Local U) :
    evaluate U 0 (onForms U s (Natural.up.localOp g v)) =
      evaluate U 0 (Natural.up.localOp g (onForms U s v)) := by
  rw [delta_sum,Natural.local_apply _ _ _ h,hg.value,delta_sum]
  change _ = wedgeOp (1 : Mat n) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : delta U s i 0 (Natural.up.localOp g v) = wedgeOp 1 (delta U s i 0 v) :=
    delta_operator h hg smooth_lefschetz s i v
  rw [he,wedgeOp_apply,wedgeOp_apply,← mul_assoc,← mul_assoc,(fundamental_commutes 1 s i).eq]

end ANNS.ChapterIII.Bidegree.FiberHodge
