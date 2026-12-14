module

public import ANNS.ChapterI.RiemannianGramDensity
public import ANNS.ChapterI.EllipticAbsoluteJacobian

/-! # Smoothness of the square root Gram density of a Riemannian bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianDensity

open scoped Bundle Classical
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {R : M → Type*} [∀ x,NormedAddCommGroup (R x)] [∀ x,InnerProductSpace ℝ (R x)]
    [TopologicalSpace (TotalSpace (Fin n → ℝ) R)] [FiberBundle (Fin n → ℝ) R]
    [VectorBundle ℝ (Fin n → ℝ) R] [ContMDiffVectorBundle ∞ (Fin n → ℝ) R 𝓘(ℝ,Fin n → ℝ)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ) R]
    (e : Trivialization (Fin n → ℝ) (TotalSpace.proj : TotalSpace (Fin n → ℝ) R → M))
    [MemTrivializationAtlas e]
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (he : c.source ⊆ e.baseSet)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ) R] in
include hc he in
theorem smooth_frame (a : Fin n) :
    ContMDiffOn 𝓘(ℝ,Fin n → ℝ) (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,Fin n → ℝ)) ∞
      (fun y ↦ (⟨c.symm y,frame e (c.symm y) a⟩ : TotalSpace (Fin n → ℝ) R)) c.target := by
  have h := (e.contMDiffOn_symm (IB := 𝓘(ℝ,Fin n → ℝ)) (n := ∞)).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).prodMk
      (contMDiffOn_const (c := Pi.basisFun ℝ (Fin n) a)))
    (fun _ hy ↦ e.mem_target.mpr (he (c.map_target hy)))
  apply h.congr
  intro y hy
  simp only [Function.comp_apply,frame,e.symmₗ_apply (R := ℝ) (he (c.map_target hy))]
  exact e.mk_symm (he (c.map_target hy)) _

include hc he in
theorem smooth_gram_entry (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ gramMatrix e (c.symm y) a b) c.target := by
  simp only [gramMatrix,Matrix.gram_apply]
  exact contMDiffOn_iff_contDiffOn.mp ((smooth_frame e c hc he a).inner_bundle (smooth_frame e c hc he b))

include hc he in
theorem smooth_density :
    ContDiffOn ℝ ∞ (fun y ↦ density e (c.symm y)) c.target := by
  apply ContDiffOn.sqrt _ (fun y hy ↦ (gramMatrix_posDef e (he (c.map_target hy))).det_pos.ne')
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  suffices hp : ∀ s : Finset (Fin n),ContDiffOn ℝ ∞
      (fun y ↦ ∏ i ∈ s,gramMatrix e (c.symm y) (σ i) i) c.target from hp _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (smooth_gram_entry e c hc he _ _).mul ih

end ANNS.RiemannianDensity
