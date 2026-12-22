module

public import ANNS.ChapterIII.OhsawaPointNorm

/-! # ANNS III.2.194. Uniform geometric decay of the errors of twisting by powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0)
    (ht : 0 < t)
variable {F g h} (D : Prepared L h F g s t c W)
    {ρ : ℝ}

def liftPower (F : L.data.Frame U) (j : ℕ) (v : (I₀).data.Kernel U p) : (E j).data.Kernel U p :=
  holomorphic (oneFrame A U) (powerFrame F j) v

variable [CompactSpace X]

include D d in
theorem band_max :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ band s t, size L h F x ≤ ρ := by
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  have k : IsCompact (band s t) := (isClosed_Icc.preimage ds).isCompact
  have sz : ContinuousOn (size L h F) (band s t) :=
    fun _ hx => (size_smooth L h F _ (D.off hx)).continuousAt.continuousWithinAt
  obtain ⟨r,hr,e⟩ := min_positive k (continuousOn_const (c:=(1:ℝ)) |>.sub sz)
    (fun x hx => sub_pos.mpr (D.small x hx))
  refine ⟨max (1-r) (1/2),lt_max_of_lt_right (by norm_num),
    max_lt (by linarith) (by norm_num),fun x hx => le_max_of_le_left ?_⟩
  linarith [show r ≤ 1 - size L h F x from e x hx]

variable [T2Space X]

theorem normSq_power_error (v : (HolBundle.Line.trivial A).data.Kernel U p) (j : ℕ) (x : X) :
    normSq g (powerMetric L h j) (error d z D.positive (liftPower F j v)) x =
      size L h F x ^ j * normSq g (unitMetric A) (error d z D.positive v) x := by
  by_cases hx : x ∈ band s t
  · rw [liftPower,normSq_convert (powerFrame F j) g _ (error d z D.positive v) _ (D.off hx)
      (error_convert (oneFrame A U) (powerFrame F j) d z D.positive v),size_power _ _ j (D.off hx)]
  rw [normSq_zero _ _ _ (x:=x) (fun r => hx (error_support d z D.positive _ r)),
    normSq_zero _ _ _ (x:=x) (fun r => hx (error_support d z D.positive _ r)),mul_zero]

variable [MeasurableSpace X] [BorelSpace X]

theorem power_error (v : (HolBundle.Line.trivial A).data.Kernel U p) (j : ℕ) (a : ∀ x ∈ band s t, size L h F x ≤ ρ) :
    ‖embed g (powerMetric L h j) p 1 (error d z D.positive (liftPower F j v))‖ ^ 2 ≤
      ρ ^ j * ‖embed g (unitMetric A) p 1 (error d z D.positive v)‖ ^ 2 := by
  rw [normSq_integral,normSq_integral,← integral_const_mul]
  apply integral_mono (normSq_integrable _ _ _) ((normSq_integrable _ _ _).const_mul _)
  intro x
  rw [normSq_power_error d z D v j x]
  by_cases hx : x ∈ band s t
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (size_pos L h F (D.off hx)).le (a x hx) j) (normSq_nonneg _ _ _ _)
  have e : x ∉ support (error d z D.positive v) := fun h => hx (error_support _ _ _ _ h)
  simp only [normSq_zero _ _ _ e,mul_zero,le_refl]

end ANNS.ChapterIII.Ohsawa


