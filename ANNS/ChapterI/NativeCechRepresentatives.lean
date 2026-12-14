module

public import ANNS.ChapterI.NativeCechAllDegrees
public import ANNS.ChapterI.FirstQuadrantSingles

/-! # Native representative formulas for Appendix A.1

The two comparison representatives occupy the literal bidegrees (0,m) and
(m,0). Equality under the comparison is characterized by an actual signed
total coboundary. This works with nontrivial flat coefficient fibers.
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

def globalTotalCycle (m : ℕ) (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) m) :
    (signedDiagram c hc A U).total.cycles m :=
  ⟨single (fun p q ↦ Cochain A U q p) 0 m (augmentation A U m a.val),by
    constructor
    · change _ ∈ FirstQuadrant.diagonal (fun p q ↦ Cochain A U q p) m
      simpa using single_diagonal (fun p q ↦ Cochain A U q p) 0 m (augmentation A U m a.val)
    · change (signedDiagram c hc A U).d (single _ 0 m (augmentation A U m a.val))=0
      rw [(signedDiagram c hc A U).d_single]
      have H : differential A (c.nativePrimalConnection hc A) U m 0 (augmentation A U m a.val)=0 := by
        rw [augmentation_d,show Open.d A (c.nativePrimalConnection hc A) (ambient U) m a.val=0
          from a.property,map_zero]
      change single (fun p q ↦ Cochain A U q p) 1 m (coboundary A U m 0 (augmentation A U m a.val))+
        single (fun p q ↦ Cochain A U q p) 0 (m+1)
          ((-1 : ℂ)^0 • differential A (c.nativePrimalConnection hc A) U m 0 (augmentation A U m a.val))=0
      rw [augmentation_closed,H,smul_zero,single_zero,single_zero,add_zero]⟩

def parallelTotalCycle (m : ℕ) (a : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) m) :
    (signedDiagram c hc A U).total.cycles m :=
  ⟨single (fun p q ↦ Cochain A U q p) m 0 a.val.val,by
    constructor
    · change _ ∈ FirstQuadrant.diagonal (fun p q ↦ Cochain A U q p) m
      simpa using single_diagonal (fun p q ↦ Cochain A U q p) m 0 a.val.val
    · change (signedDiagram c hc A U).d (single _ m 0 a.val.val)=0
      rw [(signedDiagram c hc A U).d_single]
      have H : coboundary A U 0 m a.val.val=0 := congrArg Subtype.val a.property
      change single (fun p q ↦ Cochain A U q p) (m+1) 0 (coboundary A U 0 m a.val.val)+
        single (fun p q ↦ Cochain A U q p) m 1
          ((-1 : ℂ)^m • differential A (c.nativePrimalConnection hc A) U 0 m a.val.val)=0
      rw [H,a.val.property,smul_zero,single_zero,single_zero,add_zero]⟩

def parallelClassOf (m : ℕ) : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) m →ₗ[ℂ]
    ParallelCohomology c hc A U m :=
  NonnegativeCohomology.classOf (parallelCoboundary c hc A U) (parallelCoboundary_square c hc A U) m

variable [T2Space M] [SigmaCompactSpace M]

theorem globalGeneralTotal_classOf (m : ℕ)
    (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) m) :
    globalGeneralTotalEquiv c hc A U m
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A (ambient U)) m a)=
        (signedDiagram c hc A U).total.classOf (signedDiagram c hc A U).d_square m (globalTotalCycle c hc A U m a) := by
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact flip_single (fun p q ↦ Cochain A U p q) m 0 (augmentation A U m a.val)

variable (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

omit [T2Space M] [SigmaCompactSpace M] in
theorem parallelTotal_classOf (m : ℕ)
    (a : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) m) :
    parallelTotalEquiv c hc A U j hj hU m (parallelClassOf c hc A U m a)=
      (signedDiagram c hc A U).total.classOf (signedDiagram c hc A U).d_square m
        (parallelTotalCycle c hc A U m a) := rfl

theorem deRhamCech_eq_iff_boundary (m : ℕ)
    (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A (ambient U)) m)
    (z : NonnegativeCohomology.cycles (parallelCoboundary c hc A U) m) :
    deRhamCechEquiv c hc A U j hj hU m
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A (ambient U)) m a)=
        parallelClassOf c hc A U m z ↔
      ∃ b : (signedDiagram c hc A U).total.space ((m : ℤ)-1),
        (signedDiagram c hc A U).d b.val=(parallelTotalCycle c hc A U m z).val-(globalTotalCycle c hc A U m a).val := by
  rw [← (parallelTotalEquiv c hc A U j hj hU m).injective.eq_iff,deRhamCechEquiv_via_total,
    globalGeneralTotal_classOf,parallelTotal_classOf]
  constructor
  · intro H
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp H.symm
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    apply Eq.symm
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨b,Subtype.ext hb⟩

end ANNS.NativeCechFlat
