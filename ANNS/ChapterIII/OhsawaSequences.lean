module

public import ANNS.ChapterIII.OhsawaChartTopology

/-! # ANNS III.2.194. Simultaneous approximation on all compacta with strictly increasing powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2920000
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
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A

theorem increasing_choice {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ i, P i (d i) := by
  choose u hu using fun i => eventually_atTop.1 (h i)
  let d : ℕ → ℕ := Nat.rec (u 0) (fun i z => max (z+1) (u (i+1)))
  refine ⟨d,strictMono_nat_of_lt_succ (fun i => ?_),fun i => hu i _ ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (d i)) (le_max_left _ _)
  · cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _

variable [SecondCountableTopology X]

theorem approx_sequence (g : Fundamental.Metric b) {B : ℕ → Type}
    (p : ∀ j, B j → ScalarHol A U n) (v : ScalarHol A U n)
    (h : ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∃ w : B j, ∀ x ∈ K, density g (v - p j w) x < ε) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ w : ∀ j, B (d j),
      Converges g (fun j => p (d j) (w j)) v := by
  let _ := Atlas.locallyCompact (A:=A)
  let _ : LocallyCompactSpace ↥U := U.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice (↥U)
  let E (m : ℕ) := (Subtype.val : ↥U → X) '' C m
  have k (m : ℕ) : IsCompact (E m) := (C.isCompact m).image continuous_subtypeVal
  have i (m : ℕ) : E m ⊆ U := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  obtain ⟨d,sd,t⟩ := increasing_choice (fun m =>
    h (E m) (k m) (i m) (Real.exp (-(m:ℝ))) (Real.exp_pos _))
  choose w hw using t
  refine ⟨d,sd,w,?_⟩
  intro K kK iK ε he
  have H : IsCompact ((Subtype.val : ↥U → X) ⁻¹' K) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
  obtain ⟨m,hm⟩ := C.exists_superset_of_isCompact H
  have u : Tendsto (fun j : ℕ => Real.exp (-(j:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop m,u.eventually (gt_mem_nhds he)] with j hj hε x hx
  exact (hw j x ⟨⟨x,iK hx⟩,C.subset hj (hm hx),rfl⟩).trans hε

end ANNS.ChapterIII.Ohsawa


