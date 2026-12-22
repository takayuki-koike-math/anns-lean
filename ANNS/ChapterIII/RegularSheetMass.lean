module

public import ANNS.ChapterIII.RegularSheetArea

/-! # ANNS III.2.96. Weighted sums over finite families of regular sheets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}

namespace Sheet

theorem sum_charges (P : ι → Sheet p S g) (v : ι → X → ℝ) (s : Finset ι)
    (h : ∀ y, Few (Points L A y) k) (hi : InjOn g S)
    (hr : 0 ≤ r) (ha : ∀ i ∈ s, (P i).Accepts (v i))
    (hw : ∀ i ∈ s, ∀ z ∈ S, v i z ≠ 0 → g z ∈ A ∩ closedBall x r)
    (hb : ∀ z ∈ S, ∑ i ∈ s, v i z ≤ 1) :
    ∑ i ∈ s, (P i).charge (v i) L ≤ cost k L * r^(p*2) := by
  let w (x : X) : ℂ := (↑(∑ i ∈ s, v i x) : ℂ)
  have hh : SumIntegral volume (row S (Source.base L ∘ g) w)
      (↑(∑ i ∈ s, (P i).charge (v i) L) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact row_sum (v := fun i x => (v i x : ℂ)) s
      (fun i hi => (P i).area (ha i hi) L) (fun z _ => by simp [w])
  have ho : ∀ z ∈ S, w z ≠ 0 → g z ∈ A ∩ closedBall x r := by
    intro z hz hn
    by_contra hg
    apply hn
    have he : ∀ i ∈ s, v i z = 0 := by
      intro i hi
      by_contra h
      exact hg (hw i hi z hz h)
    simp only [w,Finset.sum_eq_zero he,Complex.ofReal_zero]
  have hv : ∀ z ∈ S, ‖w z‖ ≤ 1 := by
    intro z hz
    have hk : 0 ≤ ∑ i ∈ s, v i z := Finset.sum_nonneg fun i hi => (ha i hi).nonneg z hz
    simpa only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk] using hb z hz
  have he := ball_mass h hi hr ho hv hh
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

variable (P : Sheet p S g)

def density (v : X → ℝ) (z : Model p) := v (P.param z) * J (P.frame z)

def mass (v : X → ℝ) : ℝ := ∫ z in P.domain, P.density v z

theorem mass_nonneg (hv : P.Accepts v) : 0 ≤ P.mass v :=
  setIntegral_nonneg P.isOpen.measurableSet fun _ hz =>
    mul_nonneg (hv.nonneg _ (P.maps hz)) (J_nonneg _)

theorem mass_le (hv : P.Accepts v) (hi : IntegrableOn (P.density v) P.domain volume)
    {F : Finset (H n →L[ℂ] H p)}
    (h : ∀ M : H p →L[ℂ] H n, J M ≤ d * ∑ L ∈ F, jac L M) :
    P.mass v ≤ d * ∑ L ∈ F, P.charge v L := by
  have hf : IntegrableOn (fun z => ∑ L ∈ F, P.term v L z) P.domain volume :=
    integrable_finsetSum _ fun L _ => hv.finite L
  apply le_trans (b := ∫ z in P.domain, d * ∑ L ∈ F, P.term v L z)
  · refine setIntegral_mono_on hi (hf.const_mul d) P.isOpen.measurableSet ?_
    intro z hz
    have h' := mul_le_mul_of_nonneg_left (h (P.frame z)) (hv.nonneg _ (P.maps hz))
    rw [mul_left_comm,Finset.mul_sum] at h'
    exact h'
  rw [integral_const_mul,integral_finsetSum _ (fun L _ => hv.finite L)]
  exact le_rfl

end Sheet

end ANNS.ChapterIII.RegularIntegration

