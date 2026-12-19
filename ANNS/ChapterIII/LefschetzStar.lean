module

public import ANNS.ChapterIII.LefschetzLinear

/-! # ANNS III.2.105. Identification of the adjoint by the defining wedge pairing -/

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

theorem even_commute (a b : H n) (v : Alg n) :
    Commute (gen .hol a * gen .anti b) v := by
  refine basis_induction (fun t ↦ Commute (gen .hol a * gen .anti b) t)
    (Commute.one_right _) (fun _ _ h k ↦ h.add_right k)
    (fun z _ h ↦ h.smul_right z) ?_ v
  exact fun s i _ h ↦ (two_commutes s a b (e i)).mul_right h

theorem form_commute (A : Mat n) (v : Alg n) :
    Commute (ppForm singleRow A) v := by
  rw [omega_rows]
  change _ * _ = _ * _
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((even_commute (e i) (A.row i) v).smul_left I).eq

theorem across (A : Mat n) (ha : A.IsHermitian) (v w : Alg n) :
    wedgeOp A v * barAlg n w = v * barAlg n (wedgeOp A w) := by
  rw [wedgeOp_apply,wedgeOp_apply,map_mul,bar_ppForm,show Aᴴ = A from ha,
    (form_commute _ _).eq,mul_assoc]

theorem hodge_lower (v : Alg n) : hodge n (Λ n v) = L n (hodge n v) := by
  apply pair_ext
  intro w
  rw [hodge_pair,(lef_adjoint n).symm,L,across _ (Matrix.isHermitian_one),hodge_pair]

theorem lambda_star (v : Alg n) :
    Λ n v = (starOp n).symm (L n (starOp n v)) := by
  apply (starOp n).injective
  rw [LinearEquiv.apply_symm_apply,starOp_apply,starOp_apply,hodge_lower]

theorem lambda_formula (v : Alg n) :
    (starOp n).symm (L n (starOp n v)) =
      (-I) • ∑ i : Fin n, insertAt (Fin.natAdd n i) (insertAt (i.castAdd n) v) := by
  rw [← lambda_star,Λ,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

end ANNS.ChapterIII.Bidegree.FiberHodge
