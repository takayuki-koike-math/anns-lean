module

public import ANNS.ChapterIII.FaceCarrier
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # A closed simplex is a closed cell

We drop the first barycentric coordinate. The remaining region has
nonempty interior in the sup-norm space used by `Topology.CWComplex`,
including in dimension zero. Gauge rescaling carries its interior to
the open ball.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace FaceBall

open Metric

variable {n : ℕ}

def region (n : ℕ) : Set (Fin n → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ 1}

theorem convex_region (n : ℕ) : Convex ℝ (region n) := by
  intro x hx y hy a b ha hb he
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [mul_one,mul_one,he])

theorem closed_region (n : ℕ) : IsClosed (region n) := by
  have he : region n = (⋂ i, {v : Fin n → ℝ | 0 ≤ v i}) ∩ {v | (∑ i, v i) ≤ (1 : ℝ)} := by
    ext; simp [region]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem bounded_region (n : ℕ) : Bornology.IsBounded (region n) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv => ?_⟩
  simp only [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hv.1 i)]
  exact (Finset.single_le_sum (f := v) (fun i _ => hv.1 i) (Finset.mem_univ i)).trans hv.2

theorem open_region {v : Fin n → ℝ} :
    v ∈ interior (region n) ↔ (∀ i, 0 < v i) ∧ (∑ i, v i) < 1 := by
  constructor
  · intro h
    constructor
    · intro i
      have hs : region n ⊆ (eval i) ⁻¹' Ici (0 : ℝ) := fun _ hu => hu.1 i
      have := (isOpenMap_eval i).interior_preimage_subset_preimage_interior (interior_mono hs h)
      rwa [interior_Ici] at this
    · cases n with
      | zero => simp
      | succ n =>
        let L : (Fin (n+1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
        have hs (u : Fin (n+1) → ℝ) : L u = ∑ i, u i := by simp [L]
        have hl : Surjective L := by
          intro a
          refine ⟨fun i => if i = 0 then a else 0,?_⟩
          simp [hs]
        have hi : region (n+1) ⊆ L ⁻¹' Iic 1 := fun u hu => by
          change L u ≤ 1
          rw [hs]
          exact hu.2
        have hw := (L.isOpenMap hl).interior_preimage_subset_preimage_interior (interior_mono hi h)
        rwa [interior_Iic,mem_preimage,mem_Iio,hs] at hw
  · rintro ⟨h,k⟩
    let U := (⋂ i, {w : Fin n → ℝ | 0 < w i}) ∩ {w | (∑ i, w i) < (1 : ℝ)}
    have ho : IsOpen U := (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    exact interior_maximal (show U ⊆ region n from fun _ h =>
      ⟨fun i => le_of_lt (mem_iInter.mp h.1 i),le_of_lt h.2⟩) ho
      ⟨mem_iInter.mpr h,k⟩

theorem interior_nonempty (n : ℕ) : (interior (region n)).Nonempty := by
  refine ⟨fun _ => ((n : ℝ) + 1)⁻¹,open_region.mpr ⟨fun _ => by positivity,?_⟩⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  linarith

abbrev full (n : ℕ) := closedFace (Finset.univ : Finset (Fin (n+1)))

def coords (v : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (1 - ∑ i, v i) v

theorem coords_mem {v : Fin n → ℝ} (hv : v ∈ region n) : coords v ∈ full n := by
  refine ⟨?_,fun i hi => (hi (Finset.mem_univ _)).elim,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [coords] using sub_nonneg.mpr hv.2
    | succ i => simpa [coords] using hv.1 i
  · simp [Fin.sum_univ_succ,coords]

def equivalence (n : ℕ) : region n ≃ₜ full n where
  toFun v := ⟨coords v.val,coords_mem v.property⟩
  invFun x := ⟨fun i => x.val i.succ,fun i => x.property.1 _,by
    have he := x.property.2.2
    rw [Fin.sum_univ_succ] at he
    linarith [x.property.1 0]⟩
  left_inv v := Subtype.ext (funext fun i => by simp [coords])
  right_inv x := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      have he := x.property.2.2
      rw [Fin.sum_univ_succ] at he
      simp only [coords,Fin.cons_zero]
      linarith
    | succ i => simp [coords]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [coords,Fin.cons_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_subtypeVal)
    | succ i =>
      simp only [coords,Fin.cons_succ]
      exact (continuous_apply _).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal

theorem mem_iff (v : region n) :
    v.val ∈ interior (region n) ↔ Carried ((equivalence n) v).val Finset.univ := by
  rw [open_region]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨((equivalence n) v).property,fun i _ => ?_⟩
    change 0 < coords v.val i
    cases i using Fin.cases with
    | zero => simpa [coords] using sub_pos.mpr k
    | succ i => simpa [coords] using h i
  · intro h
    have hp (i : Fin (n+1)) : 0 < coords v.val i := h.2 i (Finset.mem_univ i)
    exact ⟨fun i => by simpa [coords] using hp i.succ,
      by simpa [coords] using hp 0⟩

end FaceBall
end ANNS.ChapterIII.Triangulations
