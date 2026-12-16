module

public import ANNS.ChapterII.PrimitiveSmooth

/-! # ANNS II.3.84. Reconstruction by the actual scalar partition of unity -/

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

open OrderedCech.TopologicalComparison

open OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat

variable (E : Type*) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M) (hU : Good U)

open scoped Classical

/-- Extend a coefficient by zero off the indicated intersection. -/
def zeroExtend (z : A (GX M ℂ) U 1) (j k : κ) (x : M) : ℂ :=
  if h : x ∈ OrderedCech.meet U ![j,k] then (z ![j,k]).val ⟨x,h⟩ else 0

def IsWeighted (z : A (GX M ℂ) U 1) (f : Functions E U) : Prop :=
  ∀ (j : κ) (x : ambient U), x.val ∈ U j →
    value E U f j x.val =
      ∑ i ∈ (partition (E := E) U).finsupport x,
        (partition (E := E) U) i x • zeroExtend U z j i x.val

theorem isWeighted (w : cycles U ℂ 1) :
    IsWeighted E U (toSections U ℂ 1 w.val)
      (weighted (cocycle M 1) (flat M 1) (atlas M 1 E) U (nativeCycle E U hU w)) := by
  intro j x hj
  unfold value
  rw [weighted_formula (cocycle M 1) (flat M 1) (atlas M 1 E) U _ j hj x.property,
    ContinuousAlternatingMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hxi : x.val ∈ U i := partition_subordinate (E := E) U i
    (subset_tsupport _ (((partition (E := E) U).mem_finsupport x).mp hi))
  have hx : x.val ∈ OrderedCech.meet U ![j,i] := by intro k; fin_cases k <;> assumption
  rw [zeroExtend,dite_eq_left hx,ContinuousAlternatingMap.smul_apply]
  exact congrArg (fun y : ℂ ↦ (partition (E := E) U) i x • y)
    (native_value E U hU w ![j,i] ⟨x.val,hx⟩)

theorem example_3_84_partition (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0) :
    ∃ (a : ScalarForm E U) (f : Functions E U), IsWeighted E U z f ∧
      Represents E U a z f ∧ example_3_84 E U hU (ScalarClass E U a) = cl z hz := by
  obtain ⟨b,rfl⟩ := toSections_surjective hU.connected ℂ 1 z
  have hb : CechCochains.coboundary (sets U) ℂ 1 b = 0 :=
    toSections_injective U ℂ 2 ((toSections_d b).trans (hz.trans (map_zero _).symm))
  let w : cycles U ℂ 1 := ⟨b,hb⟩
  let v := nativeCycle E U hU w
  let a := glued (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  let f := weighted (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  have hw := weighted_delta (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  have hf := weighted_d (cocycle M 1) (flat M 1) (atlas M 1 E) U v
  exact ⟨a,f,isWeighted E U hU w,represents_of_delta E U hU a w f hf hw,
    (scalar_iff E U hU a w).mpr ⟨f,hf,hw⟩⟩

end ANNS.ChapterII.Primitive
