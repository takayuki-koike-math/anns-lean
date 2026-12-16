module

public import Oka.CutAbsolute
public import Oka.CutInvariant
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The compact-open uniformity of regular functions is induced by countably many Banach spaces. We use an exhaustion only to choose a compatible invariant metric. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)



structure SampleMetric (A : Functions X) (U : Opens X) where
  d : MetricSpace (Coeff A.R U)
  iso : IsIsometricVAdd (Coeff A.R U) (Coeff A.R U)
  complete : CompleteSpace (Coeff A.R U)
  sep : SeparableSpace (Coeff A.R U)
  emb : Topology.IsClosedEmbedding (samples A U)

include sm in
theorem sampleMetric (U : Opens X) : Nonempty (SampleMetric A U) := by
  let _ := U.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K (n : ℕ) : Compacts U := ⟨C n,C.isCompact n⟩
  let P := ∀ n, C(K n,ℂ)
  let π : Values U → P := fun x n => x (K n)
  have hp : Continuous π := continuous_pi fun n => continuous_apply _
  choose i hi using fun H : Compacts U => C.exists_superset_of_isCompact H.isCompact
  let u (H : Compacts U) : C(H,K (i H)) :=
    ⟨fun p => ⟨p.val,hi H p.property⟩,continuous_subtypeVal.subtype_mk _⟩
  let j (x : P) : Values U := fun H => (x (i H)).comp (u H)
  have hj : Continuous j := continuous_pi fun H =>
    (ContinuousMap.continuous_precomp (u H)).comp (continuous_apply _)
  let b := π ∘ (samples A U)
  have e : j ∘ b = samples A U := rfl
  have hb : Function.Injective b := by
    intro x y h
    exact (gauge (sm U).some).inj (congrArg j h)
  have hclosed : IsClosed (range (samples A U)) := (gauge (sm U).some).closed
  have hcb : IsClosed (range b) := by
    have eq : range b = (j ⁻¹' range (samples A U)) ∩ {x | π (j x) = x} := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨⟨a,rfl⟩,rfl⟩
      · rintro ⟨⟨a,ha⟩,hx⟩
        exact ⟨a,(congrArg π ha).trans hx⟩
    rw [eq]
    exact (hclosed.preimage hj).inter (isClosed_eq (hp.comp hj) continuous_id)
  let _ := UniformSpace.metricSpace P
  have hiP := invariant_iso (E := P)
  have hcP := invariant_complete (E := P)
  let _ : ∀ n, SecondCountableTopology C(K n,ℂ) := fun n => by
    let _ : SecondCountableTopology U := inferInstance
    let _ : SecondCountableTopology (K n) := inferInstanceAs (SecondCountableTopology ↥(K n : Set U))
    let _ : LocallyCompactSpace (K n) := inferInstance
    exact ContinuousMap.instSecondCountableTopology
  have hs : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (∀ n, C(K n,ℂ)))
  let d := invariantMetric P
  let _ := d.toUniformSpace
  let _ : CompleteSpace P := hcP
  let _ : SecondCountableTopology P := hs
  let _ : MetricSpace (Coeff A.R U) := MetricSpace.induced b hb d
  have h : Isometry b := fun _ _ => rfl
  refine ⟨⟨_,?_,h.isUniformInducing.completeSpace hcb.isComplete,
    h.isEmbedding.separableSpace,⟨.of_comp ?_ hp h.isEmbedding,hclosed⟩⟩⟩
  · refine ⟨fun a => Isometry.of_dist_eq fun x y => ?_⟩
    change dist (b (a+x)) (b (a+y)) = dist (b x) (b y)
    have add (v : Coeff A.R U) : b (a+v) = b a + b v := by
      unfold b
      simp only [Function.comp_apply,map_add]
      rfl
    rw [add,add]
    let _ : IsIsometricVAdd P P := hiP
    exact (isometry_add_left (b a)).dist_eq (b x) (b y)
  · rw [← e]
    exact hj.comp h.continuous

end Oka.Grauert.Cut
