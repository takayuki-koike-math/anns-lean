module

public import ANNS.ChapterIII.SurfaceOrderedCech

/-! # ANNS III.2.141. Values and boundaries on arbitrary common triples -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

def two (hi : x ∈ U i) (hj : x ∈ U j) : Tuple U 1 :=
  ⟨![i,j],x,by intro t;fin_cases t;exact hi;exact hj⟩

def three (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) : Tuple U 2 :=
  ⟨![i,j,k],x,by intro t;fin_cases t;exact hi;exact hj;exact hk⟩

theorem pair_def (a : C U 1) (hi : x ∈ U i) (hj : x ∈ U j) :
    pair a i j = a (two hi hj) := pair_eq a (two hi hj)

theorem value_def (a : C U 2) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value a i j k = a (three hi hj hk) := value_eq a (three hi hj hk)

theorem value_boundary (a : C U 1) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (δ U 1 a) i j k = pair a j k - pair a i k + pair a i j :=
  (value_def _ hi hj hk).trans (d₁ a _)

def edges (U : ι → Set X) (p : ι → ι → ℤ) : C U 1 := fun t => p (t.val 0) (t.val 1)

theorem edge_boundary (p : ι → ι → ℤ) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (δ U 1 (edges U p)) i j k = p j k - p i k + p i j := by
  rw [value_boundary _ hi hj hk,pair_def _ hj hk,pair_def _ hi hk,pair_def _ hi hj]
  rfl

def shift (a : Z U) (p : ι → ι → ℤ) : Z U :=
  ⟨a.val - δ U 1 (edges U p),LinearMap.mem_ker.mpr (by
    rw [map_sub,LinearMap.mem_ker.mp a.property,coboundary_coboundary,sub_self])⟩

theorem shift_val (a : Z U) (p : ι → ι → ℤ) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (shift a p).val i j k = value a.val i j k - (p j k - p i k + p i j) := by
  rw [← edge_boundary p hi hj hk,value_def _ hi hj hk,value_def _ hi hj hk,
    value_def _ hi hj hk]
  rfl

theorem repeated_left (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value a.val i i j = value a.val i i i := by
  linarith only [relation a hi hi hi hj]

theorem repeated_right (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value a.val i j j = value a.val j j j := by
  linarith only [relation a hi hj hj hj]

theorem reverse_pair (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value a.val i j i + value a.val i i i = value a.val j i j + value a.val j j j := by
  linarith only [relation a hi hj hi hj,repeated_left a hi hj,repeated_right a hi hj]

end ANNS.ChapterIII.SurfaceDegree