module

public import ANNS.ChapterIII.ParityColumns
public import ANNS.ChapterIII.ChernPairProduct

/-! # ANNS III.2.105. The full metric rule and both of its Dolbeault components without a degree restriction -/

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
variable {M : Functions U r r} (g : BaseMetric U)

theorem mixed_hol_product (hm : IsUnit M) (u v : Column U r) :
    onForms U .hol (pairing (includeM U r M) u v) =
      pairing (includeM U r M) (holOp (chern M) u) v +
      pairing (includeM U r M) (signC g r u) (WithFrame.component U r .anti v) := by
  induction u using column_induction with
  | ht u hu => rw [sign_type g hu,hol_product hm hu]
  | ha x y hx hy =>
    rw [contracted_add,map_add,hx,hy,map_add,map_add,contracted_add,contracted_add]
    abel

theorem mixed_d_product (hm : IsUnit M) (he : adj (includeM U r M) = includeM U r M)
    (u v : Column U r) :
    d (direction U) (pairing (includeM U r M) u v) =
      pairing (includeM U r M) (operate (chern M) u) v +
      pairing (includeM U r M) (signC g r u) (operate (chern M) v) := by
  induction u using column_induction with
  | ht u hu =>
    rw [sign_type g hu,contracted_scale]
    exact (chern_compatible hm he).pair (includeM_degree M) (chern_type M).one
      (fun i ↦ total_mem (hu i) rfl) _
  | ha x y hx hy =>
    rw [contracted_add,map_add,hx,hy,map_add,map_add,contracted_add,contracted_add]
    abel

theorem mixed_anti_product (hm : IsUnit M) (he : adj (includeM U r M) = includeM U r M)
    (u v : Column U r) :
    onForms U .anti (pairing (includeM U r M) u v) =
      pairing (includeM U r M) (WithFrame.component U r .anti u) v +
      pairing (includeM U r M) (signC g r u) (holOp (chern M) v) := by
  have h := mixed_d_product g hm he u v
  rw [d,LinearMap.add_apply,mixed_hol_product g hm,operate_decomp,
    LinearMap.add_apply,LinearMap.add_apply,contracted_add,contracted_add'] at h
  refine add_left_cancel (h.trans ?_)
  abel

end ANNS.ChapterIII.Bidegree.FiberHodge
