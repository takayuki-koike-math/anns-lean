module

public import Oka.DominantPowers
public import Oka.ShellCoordinates
public import Oka.BoundedTransfer

/-! A fixed number of holomorphic functions suffice on every shell.
Their chosen lifts to the ambient polydisc on the previous stage can be made arbitrarily small. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


def Piece.Tiny (P : Piece A) (a : A.Global) (r : ℝ) :=
  P.Lift (ρ A.R le_top a) r

theorem Piece.Tiny.norm {P : Piece A} {a : A.Global} {r : ℝ}
    (h : P.Tiny a r) (x : X) (hx : x ∈ P.inner) : ‖A.val a x‖ ≤ r := by
  obtain ⟨f,_,hb,he⟩ := h
  have e := he ⟨x,hx⟩
  rw [A.res] at e
  exact le_trans (congrArg (fun z : ℂ => ‖z‖) e).le (hb _ hx.2)

theorem Piece.tiny_zero (P : Piece A) {r : ℝ} (hr : 0 ≤ r) : P.Tiny 0 r := by
  exact ⟨fun _ => 0,analyticOnNhd_const,fun _ _ => by simpa,fun _ => by simp⟩

theorem Piece.compressed (P : Piece A) (H : IsStein A) (D : LocalDimensionLE A d)
    (hk : IsCompact K) (h : P.Protects K) (M : ℝ) {ε : ℝ} (he : 0 < ε)
    [Fintype J] (hj : 2*d < Fintype.card J) :
    ∃ f : J → A.Global, (∀ j, P.Tiny (f j) ε) ∧
      ∀ x ∈ K, ∃ j, M ≤ ‖A.val (f j) x‖ := by
  let I := {i : P.I // P.r i = 1/4}
  let s : I → A.Global := fun i => P.s i.val
  obtain ⟨w,hw,hx⟩ := Barrier.scale D hk s hj (by
    intro x hx
    obtain ⟨i,hi,hi'⟩ := h x hx
    exact ⟨⟨i,hi⟩,hi'⟩)
  let F (j : J) (i : I) (x : X) := w j i * A.val (s i) x
  have hl := Barrier.large (f := F)
    (fun _ _ => continuous_const.mul (A.continuous _)) hk hx M
  have hc := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).const_mul (Fintype.card I : ℝ)
  obtain ⟨m,hm,hb⟩ := (hl.and (hc.eventually (gt_mem_nhds (by simpa using he)))).exists
  let g (j : J) (z : P.V) := ∑ i : I, (w j i * z i.val)^m
  have hg (j : J) (z : P.V) : AnalyticAt ℂ (g j) z := by
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.mul ((ContinuousLinearMap.proj i.val : P.V →L[ℂ] ℂ).analyticAt _)).pow _
  choose f hf using fun j => H.calculus P.s ⊤ (g j) (fun _ _ => hg j _)
  refine ⟨f,?_,?_⟩
  · intro j
    refine ⟨g j,fun z _ => hg j z,?_,fun x => (A.res _ _ _).trans (hf j _)⟩
    intro z hz
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : I, (1/2:ℝ)^m := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_pow,norm_mul]
        have hv := hz i.val
        rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right,i.property] at hv
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hw j i) hv.le (norm_nonneg _) (by norm_num)).trans (by norm_num)) _
      _ ≤ ε := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact le_of_lt hb
  · intro x hx
    obtain ⟨j,hj⟩ := hm x hx
    refine ⟨j,?_⟩
    unfold Functions.val
    rw [hf]
    exact hj

end Oka.Stein
