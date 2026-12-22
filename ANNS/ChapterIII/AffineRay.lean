module

public import ANNS.ChapterIII.AffineLocal

/-! # Cutting a segment from the center of a sign cell to its boundary -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}


def ray (q : A.Label) (x : E) (t : ℝ) := center q + t • (x - center q)

theorem ray_one (q : A.Label) (x : E) : ray q x 1 = x := by
  simp [ray]

theorem ray_continuous (q : A.Label) (x : E) : Continuous (ray q x) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem ray_test (q : A.Label) (x : E) (t : ℝ) (i : J) :
    A.test i (ray q x t) = A.test i (center q) + t * (A.test i x - A.test i (center q)) := by
  simp only [test,ray,map_add,map_smul,map_sub,smul_eq_mul]
  ring

theorem ray_cell (hx : A.code x = q) {t : ℝ} (he : q ≤ A.code (ray q x t)) :
    ray q x t ∈ A.cell q := by
  intro i hi
  by_contra hn
  obtain ⟨j,hj⟩ := A.opposite i
  change ∀ x, A.test j x = - A.test i x at hj
  have h₁ : A.test i (center q) = 0 := by
    apply le_antisymm (outside (center_mem q) hn)
    by_contra! hf
    have hm : j ∈ q.val := (positive_center _).mp (by rw [hj]; exact neg_pos.mpr hf)
    have hh : 0 < A.test j (ray q x t) := he hm
    rw [hj] at hh
    exact (neg_pos.mp hh).not_ge (show 0 ≤ _ from le_of_lt hi)
  have h₂ : A.test i x = 0 := by
    apply le_antisymm (outside (show x ∈ A.cell q from hx.le) hn)
    by_contra! hf
    have hm : j ∈ q.val := (congrArg Subtype.val hx) ▸
      (show j ∈ (A.code x).val from show 0 < A.test j x by rw [hj]; exact neg_pos.mpr hf)
    have hh := (positive_center _).mpr hm
    simp [hj,h₁] at hh
  change 0 < A.test i (ray q x t) at hi
  simp [ray_test,h₁,h₂] at hi

theorem Regular.longer (h : A.Regular) (hx : A.code x = q) {t : ℝ}
    (he : A.code (ray q x t) = q) : ∃ u > t, ray q x u ∈ A.cell q := by
  have hv : ∀ᶠ u in 𝓝 t, q ≤ A.code (ray q x u) := by
    have hh := (ray_continuous q x).continuousAt.eventually (opens h.locally_finite (ray q x t))
    exact hh.mono fun u hu => he.ge.trans hu
  obtain ⟨u,hu,he⟩ := ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,hu,ray_cell hx he⟩

theorem Regular.last (h : A.Regular) (hx : A.code x = q) (hne : x ≠ center q) :
    ∃ t : ℝ, 1 < t ∧ A.code (ray q x t) < q := by
  let S := Ici (1 : ℝ) ∩ ray q x ⁻¹' A.cell q
  obtain ⟨M,hM⟩ := (h.compact q).isBounded.exists_norm_le
  have hl : S ⊆ Icc 1 ((M + ‖center q‖)/‖x - center q‖) := by
    intro t ht
    refine ⟨ht.1,(le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr ?_⟩
    have hp : 0 ≤ t := zero_le_one.trans ht.1
    calc
      _ = ‖ray q x t - center q‖ := by rw [ray,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (hM _ ht.2) _)
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter ((closed_cell _).preimage (ray_continuous q x))) hl
  obtain ⟨u,hu,hu'⟩ := h.longer hx ((congrArg A.code (ray_one q x)).trans hx)
  have hm : u ∈ S := ⟨hu.le,hu'⟩
  obtain ⟨t,ht,hmax⟩ := hc.exists_isMaxOn ⟨u,hm⟩ continuousOn_id
  refine ⟨t,hu.trans_le (hmax hm),lt_of_le_of_ne ht.2 ?_⟩
  intro he
  obtain ⟨v,hv,hv'⟩ := h.longer hx he
  exact hv.not_ge (hmax (show v ∈ S from ⟨hu.le.trans ((hmax hm).trans hv.le),hv'⟩))

theorem Regular.boundary (h : A.Regular) (hx : A.code x = q) (hne : x ≠ center q) :
    ∃ (y : E) (b : ℝ), A.code y < q ∧ 0 < b ∧ b < 1 ∧
      (1 - b) • center q + b • y = x := by
  obtain ⟨t,ht,hy⟩ := h.last hx hne
  have hp := zero_lt_one.trans ht
  refine ⟨_,t⁻¹,hy,inv_pos.mpr hp,inv_lt_one_of_one_lt₀ ht,?_⟩
  rw [ray,smul_add,inv_smul_smul₀ hp.ne',sub_smul,one_smul]
  abel

end Walls
end ANNS.ChapterIII.Triangulations
