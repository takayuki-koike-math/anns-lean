module

public import ANNS.ChapterI.HermitianNormComparison
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Uniform comparison of actual Hermitian metrics on compact sets

The local constants proved from the unit sphere are combined using a finite
subcover. Continuous positive volume densities can also vary. Neither the
pointwise norm constants nor the integrated comparison is an assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped Bundle Classical

namespace ANNS.HermitianMetric.ContinuousMetric

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : X → Type*} [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    (g h : ContinuousMetric F E)

theorem metricNorm_compact_le {K : Set X} (hK : IsCompact K) :
    ∃ c : ℝ,0 < c ∧ ∀ x ∈ K,∀ v,g.metricNorm x v ≤ c*h.metricNorm x v := by
  choose U hU hx c hc hb using (fun x ↦ g.metricNorm_locally_le h x)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU (fun x _ ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  let C := (∑ i ∈ s,c i)+1
  have hC : 0 < C := by
    have hn : 0 ≤ ∑ i ∈ s,c i := Finset.sum_nonneg (fun i _ ↦ (hc i).le)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro x hxK v
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hxK)
  apply (hb i x hxi v).trans
  apply mul_le_mul_of_nonneg_right _ (h.metricNorm_nonneg x v)
  have hiC := Finset.single_le_sum (fun j _ ↦ (hc j).le) hi
  dsimp [C]
  linarith

theorem metricNorm_compact_equivalent {K : Set X} (hK : IsCompact K) :
    ∃ c d : ℝ,0 < c ∧ 0 < d ∧ ∀ x ∈ K,∀ v,
      g.metricNorm x v ≤ c*h.metricNorm x v ∧ h.metricNorm x v ≤ d*g.metricNorm x v := by
  obtain ⟨c,hc,hb⟩ := g.metricNorm_compact_le h hK
  obtain ⟨d,hd,hb'⟩ := h.metricNorm_compact_le g hK
  exact ⟨c,d,hc,hd,fun x hx v ↦ ⟨hb x hx v,hb' x hx v⟩⟩

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiberBundle F E] [VectorBundle ℂ F E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] in
theorem metricNorm_sq (x : X) (v : E x) :
    (g.metricNorm x v)^2=((g.form x).inner v v).re :=
  Real.sq_sqrt ((g.form x).re_inner_nonneg v)

def densityEnergy (ρ : X → ℝ) (s : ∀ x,E x) (x : X) : ℝ := ρ x*(g.metricNorm x (s x))^2

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiberBundle F E] [VectorBundle ℂ F E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] in
theorem densityEnergy_eq (ρ : X → ℝ) (s : ∀ x,E x) (x : X) :
    g.densityEnergy ρ s x=ρ x*((g.form x).inner (s x) (s x)).re := by
  rw [densityEnergy,g.metricNorm_sq]

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiberBundle F E] [VectorBundle ℂ F E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] in
theorem densityEnergy_nonneg {ρ : X → ℝ} (hρ : ∀ x,0 ≤ ρ x) (s : ∀ x,E x) (x : X) :
    0 ≤ g.densityEnergy ρ s x := mul_nonneg (hρ x) (sq_nonneg _)

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
theorem densityEnergy_continuous {ρ : X → ℝ} (hρ : Continuous ρ) {s : ∀ x,E x}
    (hs : Continuous (fun x ↦ (⟨x,s x⟩ : TotalSpace F E))) : Continuous (g.densityEnergy ρ s) :=
  hρ.mul ((g.metricNorm_continuous.comp hs).pow 2)

theorem densityEnergy_compact_le {K : Set X} (hK : IsCompact K)
    {ρ σ : X → ℝ} (hρ : ContinuousOn ρ K) (hσ : ContinuousOn σ K)
    (hσpos : ∀ x ∈ K,0 < σ x) :
    ∃ c : ℝ,0 < c ∧ ∀ s : ∀ x,E x,∀ x ∈ K,g.densityEnergy ρ s x ≤ c*h.densityEnergy σ s x := by
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (hρ.div hσ (fun x hx ↦ (hσpos x hx).ne'))
  obtain ⟨d,hd,hmetric⟩ := g.metricNorm_compact_le h hK
  let B := max b 0+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B*d^2,mul_pos hB (sq_pos_of_pos hd),?_⟩
  intro s x hx
  have hratio : ρ x ≤ B*σ x := by
    apply (div_le_iff₀ (hσpos x hx)).mp
    exact ((le_abs_self _).trans (hb x hx)).trans (by dsimp [B]; linarith [le_max_left b 0])
  have hn := pow_le_pow_left₀ (g.metricNorm_nonneg x (s x)) (hmetric x hx (s x)) 2
  calc
    g.densityEnergy ρ s x ≤ (B*σ x)*(g.metricNorm x (s x))^2 :=
      mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    _ ≤ (B*σ x)*(d*h.metricNorm x (s x))^2 :=
      mul_le_mul_of_nonneg_left hn (mul_nonneg hB.le (hσpos x hx).le)
    _ = _ := by unfold densityEnergy; ring

end ANNS.HermitianMetric.ContinuousMetric
