module

public import ANNS.ChapterIII.MetricOrder

/-! # ANNS III.1.9. Construct the symmetric bilinear correction to the coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

abbrev Map (n : ℕ) := H n →L[ℂ] H n
abbrev Bilin (n : ℕ) := H n →L[ℂ] Map n

def component (a : H n → Mat n) (x : H n) (L : Map n) (u v : H n) : H n :=
  fun j ↦ -jet a x (L u) (L v) (L (e j))

def correction (a : H n → Mat n) (x : H n) (L : Map n) : Bilin n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ L (component a x L u v)
          map_add' := by
            intro v w
            rw [← map_add]
            congr 1
            funext i
            simp [component,jet_add₂,add_comm]
          map_smul' := by
            intro c v
            rw [RingHom.id_apply,← map_smul]
            congr 1
            funext i
            simp [component,jet_smul₂] }
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        change L (component a x L (u+w) v) =
          L (component a x L u v) + L (component a x L w v)
        rw [← map_add]
        congr 1
        funext i
        simp [component,jet_add,add_comm]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro v
        change L (component a x L (c • u) v) = c • L (component a x L u v)
        rw [← map_smul]
        congr 1
        funext i
        simp [component,jet_smul] }

theorem correction_apply (a : H n → Mat n) (x : H n) (L : Map n) (u v : H n) :
    correction a x L u v = L (component a x L u v) := rfl

theorem correction_symm (hs : SymmetricJet a x) (L : Map n) (u v : H n) :
    correction a x L u v = correction a x L v u := by
  rw [correction_apply,correction_apply]
  congr 1
  exact funext fun i ↦ congrArg Neg.neg (hs (L u) (L v) (L (e i)))

theorem coordinates_sum (w : H n) : ∑ i, (w i) • e i = w := by
  ext i
  simp [Finset.sum_apply,e,Pi.single_apply]

theorem h_sum {ι : Type} (A : Mat n) (f : ι → H n) (s : Finset ι) (v : H n) :
    h A v (∑ i ∈ s, f i) = ∑ i ∈ s, h A v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h_matrix]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,h_add_right,ih]

theorem correction_cancel (a : H n → Mat n) (x : H n) (L : Map n)
    (hn : ∀ u v, h (a x) (L u) (L v) = h 1 u v) (u v w : H n) :
    h (a x) (correction a x L u v) (L w) = - jet a x (L u) (L v) (L w) := by
  rw [correction_apply,hn,jet]
  conv_rhs => rw [← coordinates_sum w,map_sum,h_sum]
  rw [h_matrix,one_mulVec,dotProduct,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,h_right,Pi.star_apply,star_def]
  simp only [component,jet]
  ring

end ANNS.ChapterIII.NormalCoordinates
