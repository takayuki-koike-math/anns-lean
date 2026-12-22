module

public import ANNS.ChapterIII.OhsawaLogLevel
public import ANNS.ChapterIII.StrongExhaustion

/-! # ANNS III.2.196. Strict plurisubharmonicity at the ends of the divisor complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2310000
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
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}
open Atlas Atlas.Pure OneOne
open ANNS.ChapterIII.Ohsawa.Hartogs (inside inside_smooth levi_inside)
open Fundamental.Metric (PshExhaustion)
local notation "𝒪ₚ" b:arg U:arg => Atlas.open_pure b U

/-- A smooth plurisubharmonic exhaustion strictly plurisubharmonic off a compact set. -/
structure StrictEnd (A : Atlas X) (ψ : X → ℝ) : Prop extends PshExhaustion A ψ where
  strict : ∃ K : Set X, IsCompact K ∧ A.StrictPshOn (Plane.ofReal ψ) Kᶜ

theorem log_hessian (b : A.Pure n) (e : EqOn s (size L h F) U) (x : U) :
    levi (𝒪ₚ b U) (logLevel U s) x = centralCurvature h b x.val := by
  refine (levi_inside b (fun z => -Real.log (s z)) x).trans ?_
  rw [curvature_in_frame L h F b x.property]
  apply levi_near b
  filter_upwards [U.isOpen.eventually_mem x.property] with y hy
  rw [e hy]

include g in
theorem strict_log_end [CompactSpace X] [T2Space X] (d : A.RealCOn ∞ s univ)
    (e : EqOn s (size L h F) U) (z : ∀ x ∉ U, s x = 0)
    (a : ∀ x, (centralCurvature h b x).PosSemidef)
    (p : ∀ x ∉ U, (centralCurvature h b x).PosDef) :
    StrictEnd (A.openAtlas U) (logLevel U s) := by
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  have hj (x : X) (hx : x ∈ U) : 0 < s x := (e hx).symm ▸ size_pos L h F hx
  have hn (x : X) : 0 ≤ s x := by
    by_cases hx : x ∈ U
    · exact (hj x hx).le
    exact (z x hx).ge
  have hz (x : X) (hx : s x = 0) : (centralCurvature h b x).PosDef :=
    p x fun j => (hj _ j).ne' hx
  obtain ⟨c,q,w⟩ := positive_near L h g ds hn hz
  have sm := log_smooth b d hj
  refine ⟨⟨sm,psh_of_nonnegative (b := 𝒪ₚ b U) sm ?_,log_compact ds hj z⟩,
    _,compact_above ds z q,fun x hx => strict_of_positive (b := 𝒪ₚ b U) sm ?_⟩
  · intro y
    rw [log_hessian L h F b e]
    exact a _
  rw [log_hessian L h F b e]
  exact w _ (le_of_not_ge hx)

variable [T2Space X] [SecondCountableTopology X]

theorem StrictEnd.convex (e : StrictEnd A ψ) :
    StronglyOneConvex (example_2_31_i A.manifold) := by
  obtain ⟨K,c,k⟩ := e.strict
  refine ⟨ψ,(Atlas.space_Ck isOpen_univ).mpr e.smooth,e.compact,K,c,
    (Atlas.space_Ck_strict c.isClosed.isOpen_compl).mpr ⟨?_,k⟩⟩
  intro x _
  apply (Atlas.realC_iff (A.admits_chart x) (A.mem x)).mpr
  exact ((Atlas.realC_iff (A.admits_chart x) (A.mem x)).mp (e.smooth x trivial)).of_le (by simp)

end ANNS.ChapterIII.Ohsawa


