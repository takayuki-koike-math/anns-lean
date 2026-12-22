module

public import ANNS.ChapterIII.CupConeCoordinates

/-! # Radial decomposition of the standard simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
namespace GeometricIteration
open SubdivisionUniversal
open Matrix
open scoped Matrix
variable {p : ℕ}

theorem pos_inside {x : ModelSpace p} (h : ∀ i,0 < barycentric p x i) :
    x ∈ interior (simplex p) := by
  have ho : IsOpen (⋂ i,Set.ofPred fun y => 0 < barycentric p y i) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (barycentric_smooth i).continuous
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ho.mem_nhds (mem_iInter.mpr h)) ?_
  intro y hy
  have hh : ∀ i,0 < barycentric p y i := mem_iInter.mp hy
  exact ⟨fun i => (hh i.succ).le,sub_nonneg.mp (hh 0).le⟩

theorem of_weights (w : Fin (p+1) → ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i = 1) :
    ∃ x ∈ simplex p,barycentric p x = w := by
  rw [Fin.sum_univ_succ] at hs
  refine ⟨fun j => w j.succ,⟨fun _ => hw _,by linarith [hw 0]⟩,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => change 1 - (∑ j : Fin p,w j.succ) = w 0; linarith
  | succ j => rfl

def ray (t : ℝ) (y : ModelSpace p) : ModelSpace (p+1) := fun j => t * barycentric p y j

theorem ray_zero (t : ℝ) (y : ModelSpace p) :
    barycentric (p+1) (ray t y) 0 = 1-t := by
  change 1 - ∑ j,t * barycentric p y j = _
  rw [← Finset.mul_sum,barycentric_sum,mul_one]

theorem ray_mem {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) {y : ModelSpace p} (hy : y ∈ simplex p) :
    ray t y ∈ simplex (p+1) := by
  refine ⟨fun j => mul_nonneg ht (nonneg hy j),?_⟩
  change (∑ j,t * barycentric p y j) ≤ 1
  rwa [← Finset.mul_sum,barycentric_sum,mul_one]

theorem ray_inside {x : ModelSpace (p+1)} (hx : x ∈ interior (simplex (p+1))) :
    ∃ (t : ℝ) (y : ModelSpace p),0 < t ∧ t < 1 ∧ y ∈ interior (simplex p) ∧ x = ray t y := by
  let t := ∑ i,x i
  have ht : 0 < t := Finset.sum_pos (fun i _ => inside_pos hx i.succ) Finset.univ_nonempty
  have hl : t < 1 := sub_pos.mp (inside_pos hx 0)
  let w := fun i => x i / t
  have hw (i) : 0 < w i := div_pos (inside_pos hx i.succ) ht
  obtain ⟨y,_,hy⟩ := of_weights w (fun i => (hw i).le)
    (by unfold w; rw [← Finset.sum_div]; exact div_self ht.ne')
  refine ⟨t,y,ht,hl,pos_inside (by rw [hy]; exact hw),?_⟩
  funext j
  rw [ray,hy]
  exact (mul_div_cancel₀ (x j) ht.ne').symm

theorem cone_at (i : Fin (p+2)) (v : Tuple p) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1)
    {y : ModelSpace p} (hy : y ∈ simplex p) :
    barycentric (p+1) (param (cone i v) (ray t y)) i = (1-t)*mass (p+1) := by
  rw [param_weights _ (ray_mem ht hl hy),Fin.sum_univ_succ,ray_zero,cone_zero]
  simp [cone_missing]

theorem cone_other (i : Fin (p+2)) (v : Tuple p) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1)
    {y : ModelSpace p} (hy : y ∈ simplex p) (k : Fin (p+1)) :
    barycentric (p+1) (param (cone i v) (ray t y)) (i.succAbove k) =
      (1-t)*mass (p+1) + t * barycentric p (param v y) k := by
  rw [param_weights _ (ray_mem ht hl hy),Fin.sum_univ_succ,ray_zero,cone_zero,
    param_weights _ hy,Finset.mul_sum]
  apply congrArg ((1-t)*mass (p+1) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [cone_old]
  exact mul_assoc _ _ _

theorem cone_inside (i : Fin (p+2)) (v : Tuple p) :
    MapsTo (param (cone i v)) (interior (simplex (p+1))) (interior (simplex (p+1))) := by
  intro x hx
  obtain ⟨t,y,ht,hl,hy,rfl⟩ := ray_inside hx
  apply pos_inside
  intro k
  have h := mul_pos (sub_pos.mpr hl) (mass_pos (p+1))
  induction k using i.succAboveCases with
  | x => rw [cone_at i v ht.le hl.le (interior_subset hy)]; exact h
  | p k =>
    rw [cone_other i v ht.le hl.le (interior_subset hy)]
    exact add_pos_of_pos_of_nonneg h (mul_nonneg ht.le (nonneg (param_mem _ (interior_subset hy)) _))

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
