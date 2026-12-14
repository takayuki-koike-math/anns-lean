module

public import ANNS.ChapterI.TorusFundamentalCell
public import ANNS.ChapterI.LocalLp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # I.8.38: torus Lp lifts are locally Lp on Euclidean space

Translated fundamental cells supply a neighborhood of every point.
Compact localization uses the general finite-cover argument. No global
Euclidean Lp assumption is imposed on a periodic function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.TorusL2

theorem cell_nhds {n : ℕ} (x : Fin n → ℝ) :
    cell (fun i ↦ x i-1/2) ∈ 𝓝 x := by
  apply set_pi_mem_nhds Set.finite_univ
  intro i _
  apply Ioc_mem_nhds
  · linarith
  · linarith

theorem lift_localLp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Torus n → F} (hf : MemLp f p (haar n)) :
    LocalLp.On (lift f) p volume Set.univ := by
  apply (LocalLp.on_iff_nhds isOpen_univ).mpr
  intro x _
  exact ⟨cell (fun i ↦ x i-1/2),cell_nhds x,lift_memLp_cell hf _⟩

theorem lift_memLp_compact {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Torus n → F} (hf : MemLp f p (haar n))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    MemLp (lift f) p (volume.restrict K) :=
  (lift_localLp hf).memLp_compact (Set.subset_univ _) hK

theorem lift_locallyIntegrable {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Torus n → F} (hf : MemLp f p (haar n)) (hp : 1 ≤ p) :
    LocallyIntegrable (lift f) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  exact (lift_memLp_compact hf hK).integrable hp

end ANNS.TorusL2
