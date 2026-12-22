module

public import ANNS.ChapterIII.OhsawaLemma
public import ANNS.ChapterIII.KodairaPowerMetric
public import ANNS.ChapterIII.KodairaCompactLower

/-! # ANNS III.2.194. The estimate on the compact ambient manifold for arbitrary powers of a semipositive line bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
variable [T2Space X] [ParacompactSpace X]

local notation "E" => HolBundle.Line.power L

theorem tensor_lower (j : ℕ) (x : X)
    (hp : (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef) :
    (centralCurvature (powerMetric L h j) b x - (((j : ℝ) * c : ℝ) : ℂ) • g.val x).PosSemidef := by
  have t := hp.smul (show (0 : ℂ) ≤ (j : ℂ) from Nat.cast_nonneg j)
  rw [power_curvature,Complex.ofReal_mul,Complex.ofReal_natCast,mul_smul,
    Nat.cast_smul_eq_nsmul]
  simpa only [Nat.cast_smul_eq_nsmul,smul_sub] using t

open LocalDolbeault DisplayProbe DisplayProbe.ChernPart
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- The cut-off error v has values in the j-th power of the line bundle.
    No estimate from below away from its support is required except semipositivity. -/
theorem solve_power (e : g.Complete) (k : g.Kahler)
    (a : ∀ x, (centralCurvature h b x).PosSemidef) (hc : 0 < c)
    (d : ∀ x ∈ K, (centralCurvature h b x - (c : ℂ) • g.val x).PosSemidef)
    {j : ℕ} (hj : 0 < j) (v : Tests (E j).data n 1)
    (hv : testD (E j).data n 1 v = 0) (w : support v ⊆ K) :
    ∃ f, (f,embed g (powerMetric L h j) n 1 v) ∈
      (Hodge.dolbeault g (powerMetric L h j) n 0).graph ∧
      ‖f‖ ^ 2 ≤ ((j : ℝ) * c)⁻¹ * ‖embed g (powerMetric L h j) n 1 v‖ ^ 2 := by
  have t (x : X) : (centralCurvature (powerMetric L h j) b x).PosSemidef := by
    simpa only [power_curvature,Nat.cast_smul_eq_nsmul] using
      (a x).smul (show (0 : ℂ) ≤ (j : ℂ) from Nat.cast_nonneg j)
  obtain ⟨f,hf,_,u⟩ := line_solution g (powerMetric L h j) e k v hv
    (mul_pos (Nat.cast_pos.mpr hj) hc) t (fun x hx => tensor_lower L h g j x (d x (w hx)))
  exact ⟨f,hf,u⟩

end ANNS.ChapterIII.Ohsawa

