module

public import ANNS.ChapterIII.OhsawaPowerError

/-! # ANNS III.2.194. Small solutions on the compact manifold before dividing by the section. -/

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

open LocalDolbeault DisplayProbe DisplayProbe.ChernPart

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem solve_error (Kah : g.Kahler) (v : (I₀).data.Kernel U n)
    (a : ∀ x ∈ band s t, size L h F x ≤ ρ) {j : ℕ} (hj : 0 < j) :
    ∃ f, (f,embed g (powerMetric L h j) n 1 (error d z D.positive (liftPower F j v))) ∈
      (Hodge.dolbeault g (powerMetric L h j) n 0).graph ∧
      ‖f‖ ^ 2 ≤ ((j : ℝ) * c)⁻¹ * (ρ ^ j *
        ‖embed g (unitMetric A) n 1 (error d z D.positive v)‖ ^ 2) := by
  obtain ⟨f,hf,e⟩ := solve_power L h g g.complete_compact Kah D.nonnegative D.lower D.bound hj
    (error d z D.positive (liftPower F j v)) (error_closed _ _ _ _) (error_support _ _ _ _)
  exact ⟨f,hf,e.trans (mul_le_mul_of_nonneg_left (power_error d z D v j a)
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) D.lower.le)))⟩

theorem power_decay (c' : 0 < c) (r : 0 ≤ ρ) (r' : ρ < 1) (M : ℝ) :
    Tendsto (fun j : ℕ => ((j : ℝ) * c)⁻¹ * (ρ ^ j * M)) atTop (𝓝 0) := by
  have e := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const c'
  simpa using e.inv_tendsto_atTop.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one r r').mul_const M)

end ANNS.ChapterIII.Ohsawa
