module

public import ANNS.ChapterIII.NaturalHodgeSymbols
public import ANNS.ChapterIII.PairDifferential
public import ANNS.ChapterIII.ChernHolomorphicDifferential

/-! # ANNS III.2.105. The holomorphic part of the metric rule using the existing formula (147) -/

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


open Matrix
variable {M : Functions U r r}

theorem contracted_hol {u : Column U r} (hu : TypedColumn p q u) (v : Column U r) :
    onForms U .hol (contracted u v) =
      contracted (WithFrame.component U r .hol u) v +
        ((-1:ℂ)^(p+q)) • contracted u (WithFrame.component U r .anti v) := by
  simp only [contracted,map_sum,component_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partial_wedge _ (hu i),cbar_partial]; rfl

theorem contracted_scale (M : Square U r) (z : ℂ) (u v : Column U r) :
    pairing M (z • u) v = z • pairing M u v := by
  simp only [pair_expansion,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem contracted_neg (M : Square U r) (u v : Column U r) :
    pairing M (-u) v = -pairing M u v := by
  exact (congrArg (fun a ↦ pairing M a v) (neg_one_smul ℂ u).symm).trans
    ((contracted_scale M (-1) u v).trans (neg_one_smul ℂ (pairing M u v)))

theorem contracted_add (M : Square U r) (u v w : Column U r) :
    pairing M (u+v) w = pairing M u w + pairing M v w := by
  rw [pairing,Matrix.mulVec_add,contracted_left]
  rfl

theorem contracted_add' (M : Square U r) (u v w : Column U r) :
    pairing M u (v+w) = pairing M u v + pairing M u w := contracted_right _ _ _

theorem hol_product (hm : IsUnit M) {u : Column U r} (hu : TypedColumn p q u)
    (v : Column U r) :
    onForms U .hol (pairing (includeM U r M) u v) =
      pairing (includeM U r M) (holOp (chern M) u) v +
      pairing (includeM U r M) (((-1:ℂ)^(p+q)) • u) (WithFrame.component U r .anti v) := by
  have h := (includeM_degree M).apply hu
  rw [Nat.zero_add,Nat.zero_add] at h
  rw [contracted_scale,pairing,contracted_hol h,formula_147 hm,pairing,Matrix.mulVec_mulVec,
    include_right hm,one_mulVec]
  rfl

end ANNS.ChapterIII.Bidegree.FiberHodge
