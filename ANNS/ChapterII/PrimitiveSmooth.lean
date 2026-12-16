module

public import ANNS.ChapterII.PrimitivePeriod
public import ANNS.ChapterII.SmoothCechValues
public import ANNS.ChapterI.NativeIdentityOpenScalar

/-! # ANNS II.3.84. The actual smooth functions and their sheaf coboundary -/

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
open BundleConnection.Primal SmoothExponentialSequence

omit [T2Space M] in
theorem value_smooth (f : Functions E U) (j : κ) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (value E U f j) (U j) := by
  intro x hx
  let B := atlas M 1 E
  let W := intersection U (fun _ : Fin 1 ↦ j)
  obtain ⟨i,hi⟩ := B.modelCover.covers x
  have h := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (scalar_coordinate_smoothOn (cocycle M 1) (flat M 1) B (transitions M 1) W (f (fun _ ↦ j)) i)
  have hd := (contMDiffOn_iff_contDiffOn.mpr h).comp
    ((contMDiffOn_of_mem_maximalAtlas (B.modelCover.chart_smooth i)).mono
      (inter_subset_left (s := (B.chart i).source) (t := (U j : Set M))))
    (by
      intro z hz
      refine ⟨(B.chart i).map_source hz.1,?_⟩
      change (B.chart i).symm (B.chart i z) ∈ W
      rw [(B.chart i).left_inv hz.1]
      exact fun _ ↦ hz.2)
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffOn.contMDiffAt _ (((B.chart i).open_source.inter (U j).isOpen).mem_nhds ⟨hi,hx⟩)
  apply hd.congr
  intro z hz
  let η := toScalarSection (cocycle M 1) (flat M 1) (f (fun _ ↦ j)).val
  change η z (fun k : Fin 0 ↦ k.elim0) =
    ManifoldExteriorDerivative.coordinate (B.chart i) η (B.chart i z) 0
  rw [ManifoldExteriorDerivative.coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  erw [(B.chart i).left_inv hz.1]
  exact congrArg (η z) (Subsingleton.elim _ _)

def functions (f : Functions E U) : A (scalars E M) U 0 := fun t ↦
  ⟨fun x ↦ value E U f (t 0) x.val,fun x ↦ contMDiffAt_subtype_iff.mpr
    ((value_smooth E U f (t 0)).contMDiffAt ((U (t 0)).isOpen.mem_nhds (x.property 0)))⟩

omit [T2Space M] in
theorem sheaf_delta (a : ScalarForm E U) (z : A (GX M ℂ) U 1) (f : Functions E U)
    (hf : Represents E U a z f) (t : Fin 2 → κ) (x : OrderedCech.meet U t) :
    (d (scalars E M) U 0 (functions E U f) t).val x = -(z t).val x := by
  have h := ev_diff (functions E U f) t x.val x.property
  rw [ev_of_mem _ _ x.property,Fin.sum_univ_two,
    ev_of_mem _ _ (OrderedCech.meet_le U _ t x.property),
    ev_of_mem _ _ (OrderedCech.meet_le U _ t x.property)] at h
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul] at h
  rw [hf.2 t x,neg_sub,sub_eq_add_neg]
  exact h

theorem of_represents (a : ScalarForm E U) (z : A (GX M ℂ) U 1)
    (hz : d (GX M ℂ) U 1 z = 0) (f : Functions E U) (hf : Represents E U a z f) :
    example_3_84 E U hU (ScalarClass E U a) = cl z hz := by
  obtain ⟨b,rfl⟩ := toSections_surjective hU.connected ℂ 1 z
  have hb : CechCochains.coboundary (sets U) ℂ 1 b = 0 :=
    toSections_injective U ℂ 2 ((toSections_d b).trans (hz.trans (map_zero _).symm))
  let w : cycles U ℂ 1 := ⟨b,hb⟩
  let v := differences (cocycle M 1) (flat M 1) (atlas M 1 E) U a f hf.1
  refine (scalar_iff E U hU a w).mpr ⟨f,hf.1,?_⟩
  change (nativeCycle E U hU w).val.val = v.val.val
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  apply Open.ext (atlas M 1 E)
  intro x hx
  have h := pair (cocycle M 1) (flat M 1) (atlas M 1 E) U v f rfl i j (hx 0) (hx 1)
  rw [h]
  apply ContinuousAlternatingMap.ext
  intro u
  rw [show u = (fun k : Fin 0 ↦ k.elim0) from Subsingleton.elim _ _]
  change (_ : Fin 1 → ℂ) = _
  funext k
  fin_cases k
  exact (native_value E U hU w ![i,j] ⟨x,hx⟩).trans (hf.2 ![i,j] ⟨x,hx⟩)

theorem example_3_84_iff (a : ScalarForm E U) (z : A (GX M ℂ) U 1)
    (hz : d (GX M ℂ) U 1 z = 0) :
    example_3_84 E U hU (ScalarClass E U a) = cl z hz ↔
      ∃ f : Functions E U, Represents E U a z f :=
  ⟨example_3_84_representatives E U hU a z hz,fun ⟨f,hf⟩ ↦ of_represents E U hU a z hz f hf⟩

end ANNS.ChapterII.Primitive
