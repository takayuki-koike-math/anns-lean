module

public import ANNS.ChapterI.HurewiczForward
public import ANNS.ChapterI.HurewiczArc

/-! # Inverse on one-chains and the cycle correction
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}

open SimplicialChains
variable [PathConnectedSpace X] (o : X)

def decodeChain : Cn X 1 →ₗ[ℤ] Ab o := SimplicialChains.lift (simplices X) 1 (weight o)

theorem kills_boundary (a : Cn X 2) : decodeChain o (d X 1 a) = 0 := by
  have he : (decodeChain o).comp (d X 1) = 0 := by
    apply linearMap_ext (simplices X) 2
    intro s
    rw [LinearMap.comp_apply,triangle_boundary,map_add,map_sub]
    simp only [decodeChain,lift_generator,weight_triangle,LinearMap.zero_apply]
  exact LinearMap.congr_fun he a

def decode : Reduced X →ₗ[ℤ] Ab o :=
  (d X 1).range.liftQ (decodeChain o) (by
    rintro _ ⟨a,rfl⟩
    exact kills_boundary o a)

theorem decode_edge (p : Path x y) : decode o (edge p) = label o p := by
  change SimplicialChains.lift (simplices X) 1 (weight o)
    (generator (simplices X) (pathSimplex p)) = _
  rw [lift_generator,weight_path]

def encode : Ab o →+ H X where
  toFun a := (Group.Abelianization.lift (toCyclesMod o) a.toMul).toAdd
  map_zero' := congrArg Multiplicative.toAdd (map_one (Group.Abelianization.lift (toCyclesMod o)))
  map_add' a b := congrArg Multiplicative.toAdd
    (map_mul (Group.Abelianization.lift (toCyclesMod o)) a.toMul b.toMul)

omit [PathConnectedSpace X] in
theorem encode_mark (g : Pi1 X o) : encode o (mark g) = send o g := rfl

theorem encode_label (p : Path x y) : forget X (encode o (label o p)) =
    edge (tree o x) + edge p - edge (tree o y) := by
  rw [label,encode_mark,send_loop,forget_loop,based,edge_trans,edge_trans,edge_symm,sub_eq_add_neg]

def correction : Cn X 0 →ₗ[ℤ] Reduced X :=
  SimplicialChains.lift (simplices X) 0 (fun s ↦ edge (tree o (TopCat.toSSetObj₀Equiv s)))

theorem correction_vertex (x : X) : correction o (vertex x) = edge (tree o x) := by
  rw [correction,vertex,lift_generator,Equiv.apply_symm_apply]

theorem correction_eq (c : Cn X 1) :
    forget X (encode o (decode o (reduce X c))) = reduce X c - correction o (d X 0 c) := by
  let L : Ab o →ₗ[ℤ] H X :=
    { toFun := encode o
      map_add' := map_add _
      map_smul' := fun a x ↦ (map_zsmul (encode o) a x).trans
        (Int.cast_smul_eq_zsmul ℤ a (encode o x)).symm }
  have he : (forget X).comp (L.comp ((decode o).comp (reduce X))) =
      reduce X - (correction o).comp (d X 0) := by
    apply linearMap_ext (simplices X) 1
    intro s
    rw [← pathSimplex_arc s]
    change forget X (encode o (decode o (edge (arc s)))) =
      edge (arc s) - correction o (d X 0 (chain (arc s)))
    rw [decode_edge,encode_label,chain_boundary,map_sub,correction_vertex,correction_vertex]
    abel
  exact LinearMap.congr_fun he c

end ANNS.AlgebraicTopology.Hurewicz
