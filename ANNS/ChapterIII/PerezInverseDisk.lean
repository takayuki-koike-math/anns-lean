module

public import ANNS.ChapterIII.PerezExteriorComposition
public import ANNS.ChapterIII.PerezHausdorff
public import ANNS.ChapterIII.RiemannMapMontel
public import Mathlib.Analysis.Complex.AbsMax

/-! # ANNS III.3.23(i). Reciprocal inverse maps on a disk off the Hausdorff limit

A common disk lies in the targets of a tail of the sequence. The reciprocal
inverse maps take values in the unit disk there. One point of strict
inequality suffices to exclude a boundary value at the center in the limit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {h : ℕ → OpenPartialHomeomorph ℂ ℂ}

theorem inverse_disk_montel (ht : Tendsto K atTop (𝓝 L))
    (hh : ∀ i, ExteriorHolomorphic (K i) (h i)) {x : ℂ} (hx : x ∉ L) :
    ∃ (r : ℝ) (B : ℂ → ℂ) (φ : ℕ → ℕ), 0 < r ∧ StrictMono φ ∧
      (∀ i, ball x r ⊆ (h (φ i)).target) ∧ AnalyticOnNhd ℂ B (ball x r) ∧
      (∀ y ∈ ball x r, ‖B y‖ ≤ 1) ∧
      TendstoLocallyUniformlyOn (fun i y => ((h (φ i)).symm y)⁻¹) B atTop (ball x r) := by
  obtain ⟨s,hs,hb⟩ := Metric.isOpen_iff.mp L.isCompact.isClosed.isOpen_compl x hx
  let r := s / 2
  have hr : 0 < r := half_pos hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht r hr)
  let ψ : ℕ → ℕ := fun i => N + i
  have hψ : StrictMono ψ := fun _ _ hij => Nat.add_lt_add_left hij N
  have hd (i : ℕ) : ball x r ⊆ (h (ψ i)).target := by
    rw [(hh (ψ i)).target]
    intro y hy hyK
    have had := ANNS.HausdorffCompacts.mem_admissibleRadii_of_dist_lt
      (hN (ψ i) (Nat.le_add_right N i))
    obtain ⟨z,hz,hyz⟩ := (infDist_lt_iff L.nonempty).mp (had.2.1 y hyK)
    apply hb (show z ∈ ball x s from ?_) hz
    rw [mem_ball] at hy ⊢
    rw [dist_comm] at hyz
    unfold r at hy hyz
    linarith [dist_triangle z y x]
  let F : ℕ → ℂ → ℂ := fun i y => ((h (ψ i)).symm y)⁻¹
  have hout (i : ℕ) (y : ℂ) (hy : y ∈ ball x r) : 1 < ‖(h (ψ i)).symm y‖ :=
    (hh (ψ i)).toExterior.source_iff.mp ((h (ψ i)).map_target (hd i hy))
  have ha (i : ℕ) : AnalyticOnNhd ℂ (F i) (ball x r) :=
    fun y hy => ((hh (ψ i)).inverse y (hd i hy)).inv
      (norm_pos_iff.mp (zero_lt_one.trans (hout i y hy)))
  have hbd (i : ℕ) (y : ℂ) (hy : y ∈ ball x r) : ‖F i y‖ ≤ 1 := by
    rw [show F i y = ((h (ψ i)).symm y)⁻¹ from rfl,norm_inv]
    exact (inv_lt_one_of_one_lt₀ (hout i y hy)).le
  obtain ⟨B,φ,hφ,hB,hlim⟩ := Uniformization.montel isOpen_ball ha
    (fun _ hS _ => ⟨1,fun i y hy => hbd i y (hS hy)⟩)
  refine ⟨r,B,ψ ∘ φ,hr,hψ.comp hφ,fun i => hd (φ i),hB,?_,hlim⟩
  exact fun y hy => le_of_tendsto (hlim.tendsto_at hy).norm
    (Eventually.of_forall fun i => hbd (φ i) y hy)

theorem disk_strict {x w : ℂ} {r : ℝ} {B : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ B (ball x r)) (hb : ∀ y ∈ ball x r, ‖B y‖ ≤ 1)
    (hw : w ∈ ball x r) (hlt : ‖B w‖ < 1) : ‖B x‖ < 1 := by
  have hx : x ∈ ball x r := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hw))
  by_contra! he
  have hc : EqOn B (fun _ => B x) (ball x r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_ball isOpen_ball
      ha.differentiableOn hx (fun _ hy => (hb _ hy).trans he)
  exact hlt.not_ge ((show B w = B x from hc hw).symm ▸ he)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
