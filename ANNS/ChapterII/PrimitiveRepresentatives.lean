module

public import ANNS.ChapterII.PrimitiveComparison

/-! # ANNS II.3.84. From primitives to cocycles and from cocycles to closed forms

Both directions are proved at the level of representatives. The reverse
construction works on every open family, without acyclicity of intersections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)

def differences (a : Form c hc A U) (f : Cochain A U 0 0)
    (hf : differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val) :
    Cycle c hc A U := by
  refine ⟨⟨-coboundary A U 0 0 f,?_⟩,Subtype.ext ?_⟩
  · change differential A (c.nativePrimalConnection hc A) U 0 1 (-coboundary A U 0 0 f) = 0
    rw [map_neg,differential_coboundary,hf,augmentation_closed,neg_zero]
  · change coboundary A U 0 1 (-coboundary A U 0 0 f) = 0
    rw [map_neg,show coboundary A U 0 1 (coboundary A U 0 0 f) = 0 from
      LinearMap.congr_fun (coboundary_square A U 0 0) f,neg_zero]

/-- Our row contraction inserts an index on the left, so we negate the result.
The pointwise formula below puts the inserted index on the right. -/
def weighted (z : Cycle c hc A U) : Cochain A U 0 0 :=
  -rowPrimitive A U 0 0 z.val.val

theorem weighted_delta (z : Cycle c hc A U) : z.val.val = -coboundary A U 0 0 (weighted c hc A U z) := by
  rw [weighted,map_neg,neg_neg]
  exact (coboundary_rowPrimitive A U 0 0 z.val.val (congrArg Subtype.val z.property)).symm

omit [T2Space M] [SigmaCompactSpace M] in
theorem compatible (z : Cycle c hc A U) (f : Cochain A U 0 0)
    (hf : z.val.val = -coboundary A U 0 0 f) :
    coboundary A U 1 0 (differential A (c.nativePrimalConnection hc A) U 0 0 f) = 0 := by
  have hp : differential A (c.nativePrimalConnection hc A) U 0 1 z.val.val = 0 := z.val.property
  rw [hf,map_neg,differential_coboundary,neg_eq_zero] at hp
  exact hp

omit [T2Space M] [SigmaCompactSpace M] in
theorem glue_unique (z : Cycle c hc A U) (f : Cochain A U 0 0)
    (hf : z.val.val = -coboundary A U 0 0 f) :
    ∃! a : Form c hc A U,
      differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val := by
  obtain ⟨a,ha⟩ := (show differential A (c.nativePrimalConnection hc A) U 0 0 f ∈
      (augmentation A U 1).range by
    rw [augmentation_range]
    exact compatible c hc A U z f hf)
  have h : NativeOpenFlat.d c hc A (ambient U) 1 a = 0 := by
    apply augmentation_injective A U 2
    change augmentation A U 2 (Open.d A (c.nativePrimalConnection hc A) (ambient U) 1 a) = _
    rw [← augmentation_d,ha,differential_square,map_zero]
  exact ⟨⟨a,h⟩,ha.symm,fun b hb ↦ Subtype.ext (augmentation_injective A U 1 (hb.symm.trans ha.symm))⟩

def glued (z : Cycle c hc A U) : Form c hc A U :=
  (glue_unique c hc A U z (weighted c hc A U z) (weighted_delta c hc A U z)).exists.choose

theorem weighted_d (z : Cycle c hc A U) :
    differential A (c.nativePrimalConnection hc A) U 0 0 (weighted c hc A U z) =
      augmentation A U 1 (glued c hc A U z).val :=
  (glue_unique c hc A U z (weighted c hc A U z) (weighted_delta c hc A U z)).exists.choose_spec

variable
    (hU : ∀ q (t : Fin (q+1) → κ), (intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

include hU in
theorem local_primitives (a : Form c hc A U) :
    ∃ f : Cochain A U 0 0,
      differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val := by
  refine primitives c hc A U hU 0 0 _ ?_
  rw [augmentation_d,show Open.d A (c.nativePrimalConnection hc A) (ambient U) 1 a.val = 0
    from a.property,map_zero]

theorem comparison_weighted (z : Cycle c hc A U) :
    (comparison c hc A U hU 1).symm (parallelClassOf c hc A U 1 z) =
      formClass c hc A U (glued c hc A U z) :=
  (comparison c hc A U hU 1).symm_apply_eq.mpr
    (comparison_primitives c hc A U hU _ _ (weighted_d c hc A U z) z (weighted_delta c hc A U z)).symm

/-- Equality of classes is equivalent to a simultaneous choice of representatives.
A parallel zero-cochain corrects an arbitrary primitive without changing its derivative. -/
theorem comparison_iff (a : Form c hc A U) (z : Cycle c hc A U) :
    comparison c hc A U hU 1 (formClass c hc A U a) = parallelClassOf c hc A U 1 z ↔
      ∃ f : Cochain A U 0 0,
        differential A (c.nativePrimalConnection hc A) U 0 0 f = augmentation A U 1 a.val ∧
        z.val.val = -coboundary A U 0 0 f := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := local_primitives c hc A U hU a
    let w := differences c hc A U a f hf
    have he := (comparison_primitives c hc A U hU a f hf w rfl).symm.trans h
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp he
    have hb' : coboundary A U 0 0 b.val = -coboundary A U 0 0 f - z.val.val :=
      congrArg (fun v : Cycle c hc A U ↦ v.val.val) hb
    refine ⟨f + b.val,?_,?_⟩
    · rw [map_add,hf,b.property,add_zero]
    · rw [map_add,hb']
      abel
  · rintro ⟨f,hf,hz⟩
    exact comparison_primitives c hc A U hU a f hf z hz

end ANNS.ChapterII.Primitive
