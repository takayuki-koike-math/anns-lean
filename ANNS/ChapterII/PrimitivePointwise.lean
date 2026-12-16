module

public import ANNS.ChapterII.PrimitiveRepresentatives

/-! # ANNS II.3.84. Pointwise signs and the finite partition sum -/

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

omit [T2Space M] [SigmaCompactSpace M] in
/-- Evaluate the signed difference on an ordered pair, including the diagonal. -/
theorem pair (z : Cycle c hc A U) (f : Cochain A U 0 0)
    (hf : z.val.val = -coboundary A U 0 0 f)
    {x : M} (i j : κ) (hi : x ∈ U i) (hj : x ∈ U j) :
    (z.val.val ![i,j]).val x = (f (fun _ ↦ i)).val x - (f (fun _ ↦ j)).val x := by
  let t : Fin 2 → κ := ![i,j]
  have hx : x ∈ intersection U t := by intro k; fin_cases k <;> assumption
  have h0 : t ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 ↦ j) := by ext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 ↦ i) := by ext k; fin_cases k; rfl
  rw [hf]
  change -(coboundary A U 0 0 f t).val x = _
  rw [coboundary_apply_at A U 0 0 f t hx,Fin.sum_univ_two]
  rw [congrArg (fun s : Fin 1 → κ ↦ (f s).val x) h0,
    congrArg (fun s : Fin 1 → κ ↦ (f s).val x) h1]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul]
  abel

theorem triple (z : Cycle c hc A U) {x : M} (i j k : κ)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    (z.val.val ![j,k]).val x - (z.val.val ![i,k]).val x + (z.val.val ![i,j]).val x = 0 := by
  have h := weighted_delta c hc A U z
  rw [pair c hc A U z _ h j k hj hk,pair c hc A U z _ h i k hi hk,pair c hc A U z _ h i j hi hj]
  abel

theorem weighted_formula (z : Cycle c hc A U) (j : κ) {x : M}
    (hj : x ∈ U j) (hx : x ∈ ambient U) :
    (weighted c hc A U z (fun _ ↦ j)).val x =
      ∑ i ∈ (partition (E := E) U).finsupport ⟨x,hx⟩,
        (partition (E := E) U) i ⟨x,hx⟩ • (z.val.val ![j,i]).val x := by
  classical
  let t := fun _ : Fin 1 ↦ j
  change -(rowPrimitive A U 0 0 z.val.val t).val x = _
  rw [rowPrimitive_apply_finite A U 0 0 z.val.val t (fun _ ↦ hj) hx,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hxi : x ∈ U i := partition_subordinate (E := E) U i
    (subset_tsupport _ (((partition (E := E) U).mem_finsupport ⟨x,hx⟩).mp hi))
  have h : Matrix.vecCons i t = ![i,j] := by ext k; fin_cases k <;> rfl
  have hw := weighted_delta c hc A U z
  rw [← smul_neg,congrArg (fun s : Fin 2 → κ ↦ (z.val.val s).val x) h,
    pair c hc A U z _ hw i j hxi hj,pair c hc A U z _ hw j i hj hxi,neg_sub]

end ANNS.ChapterII.Primitive
