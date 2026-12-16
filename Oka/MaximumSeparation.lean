module

public import Oka.SteinDimension

/-! Compress a finite family to a fixed number of rows. Generic small real changes
of scale force a strict maximum in at least one row at every point of a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Barrier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}
variable [Fintype I] [Fintype J]


def wt (b : I → ℝ) (t : ℝ) (i : I) := 1 + t*b i
def ratio (b : I → ℝ) (p : I × I) (z : I → ℂ) :=
  (‖z p.2‖ - ‖z p.1‖) / (b p.1 * ‖z p.1‖ - b p.2 * ‖z p.2‖)

def Good (b : I → ℝ) (p : I × I) (z : I → ℂ) : Prop :=
  z p.1 ≠ 0 ∧ z p.2 ≠ 0 ∧ b p.1 * ‖z p.1‖ - b p.2 * ‖z p.2‖ ≠ 0

theorem ratio_diff (b : I → ℝ) (p : I × I) {z : I → ℂ} (h : Good b p z) :
    DifferentiableAt ℝ (ratio b p) z := by
  have h₁ := (differentiableAt_apply (𝕜 := ℝ) (i := p.1) (f := z)).norm ℂ h.1
  have h₂ := (differentiableAt_apply (𝕜 := ℝ) (i := p.2) (f := z)).norm ℂ h.2.1
  have hD : DifferentiableAt ℝ (fun y : I → ℂ => b p.1 * ‖y p.1‖ - b p.2 * ‖y p.2‖) z :=
    (h₁.const_mul (b p.1)).sub (h₂.const_mul (b p.2))
  have hq := (h₂.sub h₁).mul (hD.inv h.2.2)
  unfold ratio
  simpa only [div_eq_mul_inv,Pi.sub_def,Pi.inv_def,Pi.mul_def] using hq

omit [Fintype I] in
theorem ratio_eq {b : I → ℝ} (hb : Function.Injective b)
    {i j : I} (hij : i ≠ j) {t : ℝ} {z : I → ℂ}
    (hi : 0 < wt b t i * ‖z i‖)
    (he : wt b t i * ‖z i‖ = wt b t j * ‖z j‖) :
    Good b (i,j) z ∧ ratio b (i,j) z = t := by
  have hz : z i ≠ 0 := by intro h; simp [h] at hi
  have hz' : z j ≠ 0 := by intro h; rw [he] at hi; simp [h] at hi
  unfold wt at he
  have h : ‖z j‖ - ‖z i‖ = t*(b i * ‖z i‖ - b j * ‖z j‖) := by linear_combination -he
  have hn : b i * ‖z i‖ - b j * ‖z j‖ ≠ 0 := by
    intro h'
    rw [h',mul_zero] at h
    rw [sub_eq_zero.mp h] at h'
    exact hij (hb (mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) (sub_eq_zero.mp h')))
  exact ⟨⟨hz,hz',hn⟩,(div_eq_iff hn).mpr h⟩

theorem weights {b : I → ℝ} (hb : Function.Injective b)
    (D : LocalDimensionLE A d) (hk : IsCompact K) (s : I → A.Global)
    (hj : 2*d < Fintype.card J) :
    ∃ t : J → ℝ, (∀ j i, 1/2 < wt b (t j) i ∧ wt b (t j) i < 2) ∧
      ∀ x ∈ K, ∃ j, ∀ i l, i ≠ l → 0 < wt b (t j) i * ‖A.val (s i) x‖ →
        wt b (t j) i * ‖A.val (s i) x‖ ≠ wt b (t j) l * ‖A.val (s l) x‖ := by
  let Q := fun r : J → I × I => {x ∈ K | ∀ j, Good b (r j) (A.tuple s x)}
  let R := fun (r : J → I × I) (z : I → ℂ) j => ratio b (r j) z
  let T := ⋃ r, (R r ∘ A.tuple s) '' Q r
  have hT : dimH T ≤ ↑(2*d) := by
    unfold T
    rw [dimH_iUnion]
    refine iSup_le (fun r => dim_local_image D hk s (L := Q r) (fun _ h => h.1) (R r) ?_)
    exact fun _ h => differentiableAt_pi.mpr (fun j => ratio_diff _ _ (h.2 j))
  have hd : Dense Tᶜ := dense_compl_of_dimH_lt_finrank (hT.trans_lt (by
    rw [Module.finrank_pi]; exact_mod_cast hj))
  have hw : ∀ᶠ t : J → ℝ in 𝓝 0, ∀ j i, 1/2 < wt b (t j) i ∧ wt b (t j) i < 2 := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : J → ℝ => wt b (t j) i) :=
      continuous_const.add ((continuous_apply j).mul continuous_const)
    exact hc.continuousAt.eventually (Ioo_mem_nhds (by norm_num [wt]) (by norm_num [wt]))
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp hw
  obtain ⟨t,ht,ht'⟩ := hd.exists_mem_open ho ⟨_,h0⟩
  refine ⟨t,hu ht',?_⟩
  intro x hx
  by_contra! he
  choose i l hil hi hl using he
  let r := fun j => (i j,l j)
  have e (j : J) : Good b (r j) (A.tuple s x) ∧ ratio b (r j) (A.tuple s x) = t j :=
    ratio_eq hb (hil j) (hi j) (hl j)
  exact ht (mem_iUnion.mpr ⟨r,x,⟨hx,fun j => (e j).1⟩,funext fun j => (e j).2⟩)


theorem scale (D : LocalDimensionLE A d) (hk : IsCompact K) (s : I → A.Global)
    (hj : 2*d < Fintype.card J) (h : ∀ x ∈ K, ∃ i, 6 < ‖A.val (s i) x‖) :
    ∃ w : J → I → ℂ, (∀ j i, ‖w j i‖ ≤ 2) ∧
      ∀ x ∈ K, ∃ j i, 2 < ‖w j i * A.val (s i) x‖ ∧
        ∀ l, l ≠ i → ‖w j l * A.val (s l) x‖ < ‖w j i * A.val (s i) x‖ := by
  let b := fun i => ((Fintype.equivFin I i).val : ℝ)
  have hb : Function.Injective b := by
    intro i l he
    exact (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  obtain ⟨t,ht,hr⟩ := weights hb D hk s hj
  let w := fun j i => (wt b (t j) i : ℂ)
  have hw (j i) : ‖w j i‖ = wt b (t j) i := by
    unfold w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by
      linarith [(ht j i).1] : 0 < wt b (t j) i)]
  refine ⟨w,fun j i => (hw j i).le.trans (ht j i).2.le,?_⟩
  intro x hx
  obtain ⟨j,hj'⟩ := hr x hx
  obtain ⟨i,hi⟩ := h x hx
  let a := fun i => wt b (t j) i * ‖A.val (s i) x‖
  obtain ⟨k,_,hk'⟩ := Finset.univ.exists_max_image a ⟨i,Finset.mem_univ _⟩
  have ha : 2 < a k := by
    apply lt_of_lt_of_le _ (hk' i (Finset.mem_univ _))
    change 2 < wt b (t j) i * ‖A.val (s i) x‖
    nlinarith [(ht j i).1]
  simp only [norm_mul,hw]
  exact ⟨j,k,ha,fun l hl => lt_of_le_of_ne (hk' l (Finset.mem_univ _))
    (hj' k l (Ne.symm hl) (lt_trans (by norm_num) ha)).symm⟩

end Oka.Stein.Barrier
