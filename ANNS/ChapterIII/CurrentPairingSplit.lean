module

public import ANNS.ChapterIII.CurrentPairingWeights

/-! # ANNS III.2.146. Splitting the action of a current carried by a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

variable {T : Forms P k}

theorem zero_of_disjoint [T2Space X] (hT : Carries T K) (hk : IsCompact K) (ha : Carried α J)
    (hj : IsCompact J) (hs : J ⊆ a.base) (h : Disjoint J K) :
    localAction T a (read a α) = 0 := by
  let W : Opens X := ⟨Kᶜ,hk.isClosed.isOpen_compl⟩
  have i : J ⊆ (a.cut W).base := fun _ hx => ⟨hs hx,disjoint_left.mp h hx⟩
  rw [← act_restrict _ _ T (a.cut_le W) ha hj i,localAction,LinearMap.comp_apply,
    hT (a.cut W) (disjoint_left.mpr fun _ hx => hx.2),map_zero,LinearMap.zero_apply]

namespace Weights
variable (q : Weights P)

def remainder (α : P.BaseForm ⊤) : P.BaseForm ⊤ where
  val a := α.val a - ∑ i,(q.piece α i).val a
  change a b ha hb e := by
    rw [map_sub,map_sum,← α.change a b ha hb e]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => (q.piece α i).change a b ha hb e)

theorem remainder_carried (ha : Carried α J) :
    Carried (q.remainder α) (J ∩ q.regionᶜ) := by
  intro a z hz hout
  simp only [remainder,piece,map_sub,map_sum,scale_apply _ _ _ hz,← Finset.sum_smul]
  by_cases h : a.val.e.symm z ∈ J
  · have h' : a.val.e.symm z ∈ q.region := by
      by_contra e
      exact hout ⟨h,e⟩
    rw [q.sum h',one_smul,sub_self]
  rw [ha a z hz h,smul_zero,sub_self]

theorem piece_inter (ha : Carried α J) (i : q.I) :
    Carried (q.piece α i) (J ∩ q.S i) := by
  intro a z hz h
  by_cases hh : a.val.e.symm z ∈ J
  · exact q.carried α i a z hz (fun he => h ⟨hh,he⟩)
  rw [piece,scale_apply _ _ _ hz,ha a z hz hh,smul_zero]

theorem split [T2Space X] (hT : Carries T K) (hk : IsCompact K) (hc : K ⊆ q.region)
    (ha : Carried α J) (hj : IsCompact J) (hs : J ⊆ a.base) :
    localAction T a (read a α) = q.applyTo T α := by
  have h := zero_of_disjoint a hT hk (q.remainder_carried ha)
    (hj.inter_right isOpen_interior.isClosed_compl) (inter_subset_left.trans hs)
    (disjoint_left.mpr fun _ hh h => hh.2 (hc h))
  change localAction T a (read a α - ∑ i,read a (q.piece α i)) = 0 at h
  rw [map_sub,map_sum,sub_eq_zero] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact act_change _ _ T (q.piece_inter ha i) (hj.inter (q.compact i))
    (inter_subset_left.trans hs) (inter_subset_right.trans (q.sub i))

end Weights

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing