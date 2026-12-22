module

public import ANNS.ChapterIII.OhsawaChartControl

/-! # ANNS III.2.194. The topology of uniform convergence on compacta in holomorphic charts. -/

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

abbrev Windows (A : Atlas X) (n : ℕ) :=
  {a : OpenPartialHomeomorph X (H n) // A.Admits ⟨n,a⟩}

def coordinates (A : Atlas X) (U : Opens X) (n : ℕ) (v : ScalarHol A U n) :
    ∀ a : Windows A n, C(↥(chartSet a.property U),ℂ) :=
  fun a => localContinuous a.property v

abbrev compactOpen (A : Atlas X) (U : Opens X) (n : ℕ) : TopologicalSpace (ScalarHol A U n) :=
  TopologicalSpace.induced (coordinates A U n) inferInstance

theorem inducing (A : Atlas X) (U : Opens X) (n : ℕ) :
    let _ := compactOpen A U n
    Topology.IsInducing (coordinates A U n) := by
  let _ := compactOpen A U n
  exact ⟨rfl⟩

def Converges (g : Fundamental.Metric b) (f : ℕ → ScalarHol A U n)
    (v : ScalarHol A U n) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, density g (v - f j) x < ε

theorem intrinsic_tendsto [T2Space X] [CompactSpace X] (g : Fundamental.Metric b)
    {f : ℕ → ScalarHol A U n} {v : ScalarHol A U n} (h : Converges g f v) :
    let _ := compactOpen A U n
    Tendsto f atTop (𝓝 v) := by
  let _ := compactOpen A U n
  apply (inducing A U n).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro T k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨δ,r,e⟩ := chart_close a.property g k he
  refine (h _ (k.image (chartPoint a.property U).continuous) ?_ _ r).mono
    fun j hj => e v (f j) hj
  rintro _ ⟨z,_,rfl⟩
  exact chartPoint_mem a.property z

end ANNS.ChapterIII.Ohsawa
