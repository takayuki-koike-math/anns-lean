module

public import ANNS.ChapterI.MultiIndexPartials
public import ANNS.ChapterI.SmoothFieldTopology
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual canonical partial derivatives as L² classes

Compactly supported smooth functions have every canonical coordinate partial
in L². The resulting maps are complex linear; their order-zero member is
injective because Lebesgue measure is positive on nonempty open sets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothFields
open ANNS.SmoothPartials

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def compactSubmodule : Submodule ℂ (Space E ℂ) where
  carrier := {f | HasCompactSupport f.val}
  zero_mem' := by
    change HasCompactSupport (0 : E → ℂ)
    simp [HasCompactSupport]
  add_mem' hf hg := hf.add hg
  smul_mem' c f hf := hf.smul_left

variable {E} {n m : ℕ} (b : Fin n → E)

def partialLM (α : MultiIndex n m) : compactSubmodule E →ₗ[ℂ] (E → ℂ) where
  toFun f := coordinatePartial b α f.val.val
  map_add' f g := by
    funext x
    change coordinatePartial b α (fun y ↦ f.val.val y+g.val.val y) x=
      coordinatePartial b α f.val.val x+coordinatePartial b α g.val.val x
    rw [partial_eq_iteratedFDeriv b isOpen_univ ((smooth E ℂ f.val).add (smooth E ℂ g.val)).contDiffOn α (mem_univ x),
      partial_eq_iteratedFDeriv b isOpen_univ (smooth E ℂ f.val).contDiffOn α (mem_univ x),
      partial_eq_iteratedFDeriv b isOpen_univ (smooth E ℂ g.val).contDiffOn α (mem_univ x)]
    exact congrArg (fun A : E [×m]→L[ℝ] ℂ ↦ A (b ∘ canonicalDirections α))
      (iteratedFDeriv_add_apply ((smooth E ℂ f.val).of_le (by simp)).contDiffAt
        ((smooth E ℂ g.val).of_le (by simp)).contDiffAt)
  map_smul' c f := by
    funext x
    change coordinatePartial b α (fun y ↦ c • f.val.val y) x=c • coordinatePartial b α f.val.val x
    rw [partial_eq_iteratedFDeriv b isOpen_univ ((smooth E ℂ f.val).const_smul c).contDiffOn α (mem_univ x),
      partial_eq_iteratedFDeriv b isOpen_univ (smooth E ℂ f.val).contDiffOn α (mem_univ x)]
    exact congrArg (fun A : E [×m]→L[ℝ] ℂ ↦ A (b ∘ canonicalDirections α))
      (iteratedFDeriv_const_smul_apply (a := c) (i := m) (x := x)
        ((smooth E ℂ f.val).of_le (by simp)).contDiffAt)

theorem partial_smooth (α : MultiIndex n m) (f : compactSubmodule E) :
    ContDiff ℝ ∞ (partialLM b α f) :=
  contDiffOn_univ.mp (contDiffOn_word isOpen_univ (smooth E ℂ f.val).contDiffOn _)

theorem partial_compact (α : MultiIndex n m) (f : compactSubmodule E) :
    HasCompactSupport (partialLM b α f) := by
  change HasCompactSupport (word ((canonicalWord α).map b) f.val.val)
  generalize ((canonicalWord α).map b)=w
  induction w with
  | nil => exact f.property
  | cons v w ih => exact ih.fderiv_apply ℝ v

theorem partial_tsupport_subset (α : MultiIndex n m) (f : compactSubmodule E) :
    tsupport (partialLM b α f) ⊆ tsupport f.val.val := by
  change tsupport (word ((canonicalWord α).map b) f.val.val) ⊆ tsupport f.val.val
  generalize ((canonicalWord α).map b)=w
  induction w with
  | nil => exact Subset.rfl
  | cons v w ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih

variable [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

theorem partial_memLp (α : MultiIndex n m) (f : compactSubmodule E) :
    MemLp (partialLM b α f) 2 μ :=
  (partial_smooth b α f).continuous.memLp_of_hasCompactSupport (partial_compact b α f)

def partialL2 (α : MultiIndex n m) : compactSubmodule E →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (partial_memLp b μ α f).toLp (partialLM b α f)
  map_add' f g := by
    simp only [map_add]
    exact MemLp.toLp_add (partial_memLp b μ α f) (partial_memLp b μ α g)
  map_smul' c f := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul c (partial_memLp b μ α f)

theorem partialL2_ae (α : MultiIndex n m) (f : compactSubmodule E) :
    partialL2 b μ α f =ᵐ[μ] coordinatePartial b α f.val.val :=
  MemLp.coeFn_toLp (partial_memLp b μ α f)

theorem partialL2_norm_sq (α : MultiIndex n m) (f : compactSubmodule E) :
    ‖partialL2 b μ α f‖^2=∫ x,‖coordinatePartial b α f.val.val x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [partialL2_ae b μ α f] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

def zeroIndex (n : ℕ) : MultiIndex n 0 := ⟨0,by simp⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem partial_zero (f : compactSubmodule E) :
    partialLM b (zeroIndex n) f=f.val.val := by
  funext x
  rw [show partialLM b (zeroIndex n) f x=coordinatePartial b (zeroIndex n) f.val.val x from rfl,
    partial_eq_iteratedFDeriv b isOpen_univ (smooth E ℂ f.val).contDiffOn (zeroIndex n) (mem_univ x),
    iteratedFDeriv_zero_apply]

theorem partialL2_zero_injective [μ.IsOpenPosMeasure] :
    Injective (partialL2 b μ (zeroIndex n)) := by
  intro f g h
  have hae := (MemLp.toLp_eq_toLp_iff (partial_memLp b μ (zeroIndex n) f)
    (partial_memLp b μ (zeroIndex n) g)).mp h
  rw [partial_zero,partial_zero] at hae
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  exact congrFun ((f.val.val.continuous.ae_eq_iff_eq μ g.val.val.continuous).mp hae)

end ANNS.SmoothFields
