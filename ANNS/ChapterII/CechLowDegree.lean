module

public import ANNS.ChapterII.OrderedCech

/-! # ANNS II.3.75. The two lowest coboundaries and identities on all subopens -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable (P : X.Presheaf AddCommGrpCat.{u}) (U : ι → Opens X)

variable {W : Opens X}

def part {n : ℕ} (c : C P U n) (t : Fin (n+1) → ι) (h : W ≤ meet U t) : S P W :=
  res P h (c t)

theorem part_congr {n : ℕ} (c : C P U n) {t r : Fin (n+1) → ι} {ht : W ≤ meet U t}
    {hr : W ≤ meet U r} (e : t = r) : part P U c t ht = part P U c r hr := by
  subst r
  rfl

def point (f : C P U 0) (j : ι) (hj : W ≤ U j) : S P W :=
  part P U f (fun _ ↦ j) (fun _ h _ ↦ hj h)

def edge (g : C P U 1) (j k : ι) (hj : W ≤ U j) (hk : W ≤ U k) : S P W :=
  part P U g ![j,k] (by
    intro x hx i
    fin_cases i
    · exact hj hx
    · exact hk hx)

theorem delta_zero (f : C P U 0) (j k : ι) (hj : W ≤ U j) (hk : W ≤ U k) :
    edge P U (coboundary P U 0 f) j k hj hk = point P U f k hk - point P U f j hj := by
  unfold edge point part
  rw [coboundary_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,map_add,map_neg,
    res_res,sub_eq_add_neg]
  congr 1
  · exact part_congr P U f (by funext i; fin_cases i; rfl)
  · apply congrArg Neg.neg
    exact part_congr P U f (by funext i; fin_cases i; rfl)

theorem delta_one (g : C P U 1) (j k l : ι) (hj : W ≤ U j) (hk : W ≤ U k) (hl : W ≤ U l) :
    part P U (coboundary P U 1 g) ![j,k,l] (by
      intro x hx i
      fin_cases i
      · exact hj hx
      · exact hk hx
      · exact hl hx) =
    edge P U g k l hk hl - edge P U g j l hj hl + edge P U g j k hj hk := by
  unfold edge part
  rw [coboundary_apply,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,
    neg_one_sq,one_smul,neg_smul,map_add,map_neg,res_res,sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)) ?_
  all_goals exact part_congr P U g (by funext i; fin_cases i <;> rfl)

theorem cocycle_edges (g : C P U 1) (hg : coboundary P U 1 g = 0)
    (j k l : ι) (hj : W ≤ U j) (hk : W ≤ U k) (hl : W ≤ U l) :
    edge P U g j j hj hj = 0 ∧ edge P U g k j hk hj = -edge P U g j k hj hk ∧
    edge P U g j k hj hk + edge P U g k l hk hl + edge P U g l j hl hj = 0 := by
  have d (u v : ι) (hu : W ≤ U u) (hv : W ≤ U v) :
      edge P U g u v hu hv + edge P U g j u hj hu = edge P U g j v hj hv := by
    have h := delta_one P U g j u v hj hu hv
    rw [hg] at h
    have hz : (0 : S P W) = _ := (map_zero _).symm.trans h
    exact sub_eq_zero.mp (by rw [hz]; abel)
  have h₀ := add_right_cancel ((d j j hj hj).trans (zero_add _).symm)
  refine ⟨h₀,eq_neg_of_add_eq_zero_left ((d k j hk hj).trans h₀),?_⟩
  rw [add_comm (edge P U g j k hj hk),d k l hk hl,add_comm,d l j hl hj,h₀]

end OrderedCech

end ANNS.ChapterII
