module

public import ANNS.ChapterI.NativeCechRepresentatives
public import ANNS.ChapterI.FirstQuadrantSingles

/-! # Appendix A.1.5 for actual native flat coefficients

The proved general comparison has the source's degree-one minus sign
and degree-two d(b+f)=n-F formula, even with nontrivial flat fibers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechFlat
open BundleConnection.Primal NativeCechForms FirstQuadrant

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)

variable [T2Space M] [SigmaCompactSpace M]
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

theorem deRhamCech_degreeOne_primitives (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) 1)
    (u : Cochain A U 0 0) (hu : differential A (c.nativePrimalConnection hc A) U 0 0 u=augmentation A U 1 a.val)
    (z : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) 1)
    (hz : z.val.val= -coboundary A U 0 0 u) :
    deRhamCechEquiv c hc A U j hj hU 1 (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A (ambient U)) 1 a)=parallelClassOf c hc A U 1 z := by
  apply (deRhamCech_eq_iff_boundary c hc A U j hj hU 1 a z).mpr
  let C := fun p q ↦ Cochain A U q p
  refine ⟨⟨-single C 0 0 u,?_⟩,?_⟩
  · exact (FirstQuadrant.diagonal C 0).neg_mem (single_diagonal C 0 0 u)
  · change (signedDiagram c hc A U).d (-single C 0 0 u)=
      single C 1 0 (z.val.val)-single C 0 1 (augmentation A U 1 a.val)
    rw [map_neg,(signedDiagram c hc A U).d_single]
    change -(single C 1 0 (coboundary A U 0 0 u)+single C 0 1 ((-1 : ℂ)^0 • differential A (c.nativePrimalConnection hc A) U 0 0 u))=
      single C 1 0 (z.val.val)-single C 0 1 (augmentation A U 1 a.val)
    rw [pow_zero,one_smul,hu,hz,single_neg]
    abel

theorem deRhamCech_degreeTwo_zigzag (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) 2)
    (f : Cochain A U 0 1) (b : Cochain A U 1 0)
    (z : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) 2)
    (hf : coboundary A U 0 1 f=z.val.val)
    (hb : coboundary A U 1 0 b=differential A (c.nativePrimalConnection hc A) U 0 1 f)
    (hdb : differential A (c.nativePrimalConnection hc A) U 1 0 b= -augmentation A U 2 a.val) :
    deRhamCechEquiv c hc A U j hj hU 2 (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A (ambient U)) 2 a)=parallelClassOf c hc A U 2 z := by
  apply (deRhamCech_eq_iff_boundary c hc A U j hj hU 2 a z).mpr
  let C := fun p q ↦ Cochain A U q p
  refine ⟨⟨single C 0 1 b+single C 1 0 f,?_⟩,?_⟩
  · exact (FirstQuadrant.diagonal C 1).add_mem (single_diagonal C 0 1 b) (single_diagonal C 1 0 f)
  · change (signedDiagram c hc A U).d (single C 0 1 b+single C 1 0 f)=
      single C 2 0 (z.val.val)-single C 0 2 (augmentation A U 2 a.val)
    rw [map_add,(signedDiagram c hc A U).d_single,(signedDiagram c hc A U).d_single]
    change (single C 1 1 (coboundary A U 1 0 b)+single C 0 2 ((-1 : ℂ)^0 • differential A (c.nativePrimalConnection hc A) U 1 0 b))+
      (single C 2 0 (coboundary A U 0 1 f)+single C 1 1 ((-1 : ℂ)^1 • differential A (c.nativePrimalConnection hc A) U 0 1 f))=
        single C 2 0 (z.val.val)-single C 0 2 (augmentation A U 2 a.val)
    rw [pow_zero,one_smul,pow_one]
    have hn : (-1 : ℂ) • differential A (c.nativePrimalConnection hc A) U 0 1 f= -differential A (c.nativePrimalConnection hc A) U 0 1 f := by
      exact neg_one_smul (R := ℂ) (differential A (c.nativePrimalConnection hc A) U 0 1 f)
    rw [hn,hf,hb,hdb,single_neg,single_neg]
    abel

end ANNS.NativeCechFlat
