module

public import ANNS.ChapterI.ProjectiveRealCells
public import Mathlib.Topology.CWComplex.Classical.Finite

/-! # ANNS I.7.16: the finite CW structure of complex projective space

In homogeneous N-space, the cell indexed by k < N has real dimension 2k.
Its characteristic map, interior, closure and lower-dimensional attaching
boundary are the actual maps and subspaces constructed in ProjectiveRealCells.
This follows the Appendix's reference to Hatcher, Example 0.6.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric Filter
open scoped LinearAlgebra.Projectivization Classical

namespace ANNS.Projective

/-- There is exactly one cell in each even dimension 0,2,...,2(N-1). -/
def cellIndex (N n : ℕ) := {k : Fin N // 2*k.val = n}

instance (N n : ℕ) : Finite (cellIndex N n) := by unfold cellIndex; infer_instance

instance (N n : ℕ) : Subsingleton (cellIndex N n) := by
  refine ⟨fun i j ↦ ?_⟩
  apply Subtype.ext
  apply Fin.ext
  have hi := i.property
  have hj := j.property
  omega

def cellMap {N n : ℕ} (i : cellIndex N n) :
    PartialEquiv (Fin n → ℝ) (ℙ ℂ (Fin N → ℂ)) :=
  i.property ▸ realCell i.val

theorem cellMap_source {N n : ℕ} (i : cellIndex N n) :
    (cellMap i).source = ball 0 1 := by
  rcases i with ⟨k,rfl⟩
  rfl

theorem cellMap_continuousOn {N n : ℕ} (i : cellIndex N n) :
    ContinuousOn (cellMap i) (closedBall 0 1) := by
  rcases i with ⟨k,rfl⟩
  exact (continuous_realCharacteristic k).continuousOn

theorem cellMap_continuousOn_symm {N n : ℕ} (i : cellIndex N n) :
    ContinuousOn (cellMap i).symm (cellMap i).target := by
  rcases i with ⟨k,rfl⟩
  exact realCell_continuousOn_symm k

theorem cellMap_image_ball {N n : ℕ} (i : cellIndex N n) :
    cellMap i '' ball 0 1 = stratum i.val := by
  rcases i with ⟨k,rfl⟩
  exact image_realCharacteristic_ball k

theorem cellMap_image_closedBall {N n : ℕ} (i : cellIndex N n) :
    cellMap i '' closedBall 0 1 = flag i.val := by
  rcases i with ⟨k,rfl⟩
  exact image_realCharacteristic_closedBall k

theorem eventually_empty_cellIndex (N : ℕ) : ∀ᶠ n in atTop, IsEmpty (cellIndex N n) := by
  apply eventually_atTop.mpr
  refine ⟨2*N,fun n hn ↦ ⟨fun i ↦ ?_⟩⟩
  have hi := i.property
  have hk := i.val.isLt
  omega

theorem cellMap_pairwiseDisjoint (N : ℕ) :
    (univ : Set (Σ n, cellIndex N n)).PairwiseDisjoint
      (fun ni ↦ cellMap ni.2 '' ball 0 1) := by
  intro a _ b _ hab
  rcases a with ⟨_,⟨k,rfl⟩⟩
  rcases b with ⟨_,⟨j,rfl⟩⟩
  change Disjoint (realCharacteristic k '' ball 0 1) (realCharacteristic j '' ball 0 1)
  rw [image_realCharacteristic_ball,image_realCharacteristic_ball]
  apply strata_disjoint
  intro he
  subst j
  exact hab rfl

theorem cellMap_boundary {N n : ℕ} (i : cellIndex N n) :
    MapsTo (cellMap i) (sphere 0 1)
      (⋃ (m < n) (j : cellIndex N m), cellMap j '' closedBall 0 1) := by
  rcases i with ⟨k,rfl⟩
  intro x hx
  obtain ⟨j,hjk,hj⟩ := realCharacteristic_boundary k x hx
  apply mem_iUnion.mpr
  refine ⟨2*j.val,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨⟨j,rfl⟩,?_⟩⟩⟩
  rw [cellMap_image_closedBall]
  exact hj.2

theorem iUnion_cellMap_closedBall (N : ℕ) :
    (⋃ (n : ℕ) (i : cellIndex N n), cellMap i '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨k,hk⟩ := exists_stratum p
  refine mem_iUnion.mpr ⟨2*k.val,mem_iUnion.mpr ⟨⟨k,rfl⟩,?_⟩⟩
  rw [cellMap_image_closedBall]
  exact hk.2

/-- I.7.16: a genuine finite CW structure on the quotient-topology projective space. -/
@[instance_reducible] def cwStructure (N : ℕ) : CWComplex (univ : Set (ℙ ℂ (Fin N → ℂ))) :=
  CWComplex.mkFinite _ (cellIndex N) (fun _ ↦ cellMap)
    (eventually_empty_cellIndex N) (fun _ ↦ inferInstance)
    (fun _ ↦ cellMap_source) (fun _ ↦ cellMap_continuousOn)
    (fun _ ↦ cellMap_continuousOn_symm) (cellMap_pairwiseDisjoint N)
    (fun _ ↦ cellMap_boundary) (iUnion_cellMap_closedBall N)

theorem finite_cwStructure (N : ℕ) :
    letI := cwStructure N
    CWComplex.Finite (univ : Set (ℙ ℂ (Fin N → ℂ))) :=
  CWComplex.finite_mkFinite _ (cellIndex N) (fun _ ↦ cellMap)
    (eventually_empty_cellIndex N) (fun _ ↦ inferInstance)
    (fun _ ↦ cellMap_source) (fun _ ↦ cellMap_continuousOn)
    (fun _ ↦ cellMap_continuousOn_symm) (cellMap_pairwiseDisjoint N)
    (fun _ ↦ cellMap_boundary) (iUnion_cellMap_closedBall N)

theorem cellIndex_card_even {N k : ℕ} (hk : k < N) : Nat.card (cellIndex N (2*k)) = 1 := by
  let : Unique (cellIndex N (2*k)) :=
    { default := ⟨⟨k,hk⟩,rfl⟩
      uniq := fun _ ↦ Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem cellIndex_empty_odd (N k : ℕ) : IsEmpty (cellIndex N (2*k+1)) := by
  refine ⟨fun i ↦ ?_⟩
  have hi := i.property
  omega

theorem cellIndex_empty_above (N n : ℕ) (hn : 2*N ≤ n) : IsEmpty (cellIndex N n) := by
  refine ⟨fun i ↦ ?_⟩
  have hi := i.property
  have hk := i.val.isLt
  omega

/-- In CP^n the 2k-dimensional cell count is one for every k ≤ n. -/
theorem mini_exercise_7_16_cell_count (n k : ℕ) (hk : k ≤ n) :
    letI := cwStructure (n+1)
    Nat.card (Topology.CWComplex.cell (univ : Set (ℙ ℂ (Fin (n+1) → ℂ))) (2*k)) = 1 := by
  change Nat.card (cellIndex (n+1) (2*k)) = 1
  exact cellIndex_card_even (Nat.lt_succ_of_le hk)

theorem mini_exercise_7_16_no_odd_cells (n k : ℕ) :
    letI := cwStructure (n+1)
    IsEmpty (Topology.CWComplex.cell (univ : Set (ℙ ℂ (Fin (n+1) → ℂ))) (2*k+1)) :=
  cellIndex_empty_odd (n+1) k

theorem mini_exercise_7_16_no_higher_cells (n d : ℕ) (hd : 2*n < d) :
    letI := cwStructure (n+1)
    IsEmpty (Topology.CWComplex.cell (univ : Set (ℙ ℂ (Fin (n+1) → ℂ))) d) := by
  change IsEmpty (cellIndex (n+1) d)
  refine ⟨fun i ↦ ?_⟩
  have hi := i.property
  have hk := i.val.isLt
  omega

end ANNS.Projective
