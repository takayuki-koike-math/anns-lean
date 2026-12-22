module

public import ANNS.ChapterIII.FiberLaurentExpansion

/-! # ANNS III.2.209. Scalar multiplication and the coefficient of a function constant on each fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}

theorem SeriesOn.scalar (c : ℂ) {a : ℤ → ℂ} (h : SeriesOn R f a) :
    SeriesOn R (fun z => c * f z) (fun n => c * a n) := by
  intro z hz
  exact ((h z hz).mul_left c).congr_fun (fun _ => mul_assoc _ _ _)

theorem series_constant (R : ℝ) (c : ℂ) :
    SeriesOn R (fun _ => c) (fun n => if n = 0 then c else 0) := by
  intro z _
  refine (hasSum_ite_eq (0 : ℤ) c).congr_fun ?_
  intro k
  by_cases h : k = 0
  · simp [h]
  simp [h]

theorem expand_constant (r : Radial A) (c : ℂ) (n : ℤ) :
    expand A (fun _ => c) n = if n = 0 then c else 0 :=
  (series_constant _ c).recover r.base.1 n

theorem expand_of_product (r : Radial A) (hf : AnalyticOnNhd ℂ f A) (c : ℂ)
    (e : ∀ w ∈ A, g w = c * f w) (n : ℤ) :
    expand A g n = c * expand A f n :=
  ((SeriesOn.scalar c (r.series hf r.base)).congr (g := g)
    (fun _ hw => (e _ (r.circle r.base hw)).symm)).recover r.base.1 n

theorem expand_of_equal (r : Radial A) (hf : AnalyticOnNhd ℂ f A)
    (e : ∀ w ∈ A, g w = f w) : expand A g = expand A f :=
  funext (((r.series hf r.base).congr (g := g)
    (fun _ hw => (e _ (r.circle r.base hw)).symm)).recover r.base.1)

end ANNS.ChapterIII.FiberExpansion.Laurent

