module

public import ANNS.ChapterI.SimplexStandardCoordinates

/-! # Smooth affine maps between the actual integration simplices

An arbitrary tuple of target vertices defines a globally smooth affine map
on the ambient Euclidean spaces. On the closed simplex it is exactly the
barycentric combination used by mathlib's ordinary singular simplices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Convexity
open scoped BigOperators ContDiff

namespace ANNS.SimplexCurrents
open BoxFormStokes

variable {m n : ℕ}

def affineMap (v : Fin (m+1) → simplex n) (y : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ i,barycentric m y i*(v i).val j

theorem barycentric_smooth (i : Fin (m+1)) : ContDiff ℝ ∞ (fun y : Fin m → ℝ ↦ barycentric m y i) := by
  cases i using Fin.cases with
  | zero => change ContDiff ℝ ∞ (fun y : Fin m → ℝ ↦ 1-∑ j,y j); fun_prop
  | succ i => change ContDiff ℝ ∞ (fun y : Fin m → ℝ ↦ y i); fun_prop

theorem affineMap_smooth (v : Fin (m+1) → simplex n) : ContDiff ℝ ∞ (affineMap v) := by
  apply contDiff_pi.mpr
  intro j
  exact ContDiff.sum (fun i _ ↦ (barycentric_smooth i).mul contDiff_const)

theorem affineMap_standard (v : Fin (m+1) → simplex n) (x : simplex m) :
    affineMap v x.val=(fromStandard n ((toStandard m x).iConvexComb (fun i ↦ toStandard n (v i)))).val := by
  funext j
  change (∑ i,barycentric m x.val i*(v i).val j)=
    ((toStandard m x).iConvexComb (fun i ↦ toStandard n (v i))).weights j.succ
  rw [SubdivisionAffine.combination_weights]
  rfl

theorem affineMap_mem (v : Fin (m+1) → simplex n) {x : Fin m → ℝ} (hx : x ∈ simplex m) :
    affineMap v x ∈ simplex n := by
  rw [affineMap_standard v ⟨x,hx⟩]
  exact (fromStandard n _).property

def affineSimplex (v : Fin (m+1) → simplex n) (x : simplex m) : simplex n :=
  ⟨affineMap v x.val,affineMap_mem v x.property⟩

theorem toStandard_affineSimplex (v : Fin (m+1) → simplex n) (x : simplex m) :
    toStandard n (affineSimplex v x)=(toStandard m x).iConvexComb (fun i ↦ toStandard n (v i)) := by
  have h : affineSimplex v x=fromStandard n ((toStandard m x).iConvexComb (fun i ↦ toStandard n (v i))) :=
    Subtype.ext (affineMap_standard v x)
  rw [h,toStandard_fromStandard]

def vertex (n : ℕ) (i : Fin (n+1)) : simplex n := fromStandard n (.single i)

theorem toStandard_vertex (n : ℕ) (i : Fin (n+1)) : toStandard n (vertex n i)=.single i :=
  toStandard_fromStandard n _

theorem combination_single_map (f : Fin (m+1) → Fin (n+1)) (w : StdSimplex ℝ (Fin (m+1))) :
    w.iConvexComb (fun i ↦ StdSimplex.single (f i))=w.map f := by
  classical
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  rw [SubdivisionAffine.combination_weights,StdSimplex.weights_map,Finsupp.mapDomain_fintype]
  simp only [Finsupp.coe_finsetSum,Finset.sum_apply,StdSimplex.weights_single,Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

def parameterMap (f : Fin (m+1) → Fin (n+1)) : (Fin m → ℝ) → (Fin n → ℝ) :=
  affineMap (fun i ↦ vertex n (f i))

theorem parameterMap_smooth (f : Fin (m+1) → Fin (n+1)) : ContDiff ℝ ∞ (parameterMap f) :=
  affineMap_smooth _

theorem parameterMap_mem (f : Fin (m+1) → Fin (n+1)) {x : Fin m → ℝ} (hx : x ∈ simplex m) :
    parameterMap f x ∈ simplex n := affineMap_mem _ hx

theorem parameterMap_standard (f : Fin (m+1) → Fin (n+1)) (w : StdSimplex ℝ (Fin (m+1))) :
    parameterMap f (fromStandard m w).val=(fromStandard n (w.map f)).val := by
  rw [parameterMap,affineMap_standard,toStandard_fromStandard]
  simp only [toStandard_vertex,combination_single_map]

end ANNS.SimplexCurrents
