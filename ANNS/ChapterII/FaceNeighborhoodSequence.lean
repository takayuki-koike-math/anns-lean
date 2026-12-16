module

public import ANNS.ChapterII.FaceNeighborhoodRefinement

/-! # ANNS II.3.118. Cofinality for every cover, with an optional prescribed shrink at each step. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)


namespace GoodFamily

abbrev area (P : GoodFamily Z) := iSup P.U

theorem closure_eq (P : GoodFamily Z) :
    closure (P.area : Set X) = ⋃ i, closure (P.U i : Set X) := by
  have := P.finite
  have h : (P.area : Set X) = ⋃ i, (P.U i : Set X) := by
    ext x; exact Opens.mem_iSup.trans mem_iUnion.symm
  rw [h,closure_iUnion_of_finite]

theorem compact_area (P : GoodFamily Z) : IsCompact (closure (P.area : Set X)) := by
  have := P.finite
  rw [P.closure_eq]
  exact isCompact_iUnion P.compact

def Below (Q P : GoodFamily Z) : Prop :=
  ∃ r : Refinement P.U Q.U, ∀ j, closure (Q.U j : Set X) ⊆ (P.U (r.index j) : Set X)

theorem Below.closure_subset {Q P : GoodFamily Z} (h : Below Q P) :
    closure (Q.area : Set X) ⊆ (P.area : Set X) := by
  obtain ⟨r,hr⟩ := h
  rw [Q.closure_eq]
  exact iUnion_subset fun j x hx ↦ Opens.mem_iSup.mpr ⟨_,hr j hx⟩

def Cofinal (P : ℕ → GoodFamily Z) : Prop :=
  ∀ {I : Type u} (B : I → Opens X), Z ⊆ (iSup B : Opens X) →
    ∃ m, Nonempty (Refinement B (P m).U)

end GoodFamily

open GoodFamily

include T in
theorem good_sequence (hZ : IsCompact Z) (V : GoodFamily Z → Opens X)
    (hv : ∀ P, Z ⊆ (V P : Set X)) :
    ∃ P : ℕ → GoodFamily Z, (∀ n, Below (P (n+1)) (P n)) ∧
      (∀ n, closure ((P (n+1)).area : Set X) ⊆ (V (P n) : Set X)) ∧ Cofinal P := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let W (n : ℕ) (P : GoodFamily Z) (z : Z) : Opens X :=
    V P ⊓ ⟨Metric.ball z.val (δ n),Metric.isOpen_ball⟩
  choose f r hf using fun (n : ℕ) (P : GoodFamily Z) ↦
    refine_good T hZ P.U P.covers (W n P)
      (fun z ↦ ⟨hv P z.property,Metric.mem_ball_self (hd n)⟩)
  let P : ℕ → GoodFamily Z := Nat.rec (good_start T hZ).some f
  refine ⟨P,fun n ↦ ⟨r n (P n),fun j ↦ (hf n (P n) j).1⟩,?_,?_⟩
  · intro n
    rw [closure_eq]
    refine iUnion_subset fun j ↦ ?_
    obtain ⟨z,hz⟩ := (hf n (P n) j).2
    exact fun _ hx ↦ (hz hx).1
  · intro I B hb
    obtain ⟨ε,he,hh⟩ := lebesgue_number_lemma_of_metric hZ
      (fun i ↦ (B i).isOpen) (fun _ hx ↦ mem_iUnion.mpr (Opens.mem_iSup.mp (hb hx)))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    have aux (j : (P (n+1)).J) : ∃ i, (P (n+1)).U j ≤ B i := by
      obtain ⟨z,hz⟩ := (hf n (P n) j).2
      obtain ⟨i,hi⟩ := hh z.val z.property
      exact ⟨i,fun _ hx ↦ hi (Metric.ball_subset_ball hn.le (hz (subset_closure hx)).2)⟩
    choose ρ hρ using aux
    exact ⟨n+1,⟨⟨ρ,hρ⟩⟩⟩

end ANNS.ChapterII.FaceNeighborhood
