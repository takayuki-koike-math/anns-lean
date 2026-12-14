module

public import ANNS.ChapterI.PuncturedProper
public import ANNS.ChapterI.GraphLinearCoordinates

/-! # I.8.66. Exactly 2n+1 smooth harmonic functions on every finitely punctured Euclidean space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem linear_harmonic (A : E →L[ℝ] ℝ) (x : E) : HarmonicAt A x := by
  refine ⟨A.contDiff.contDiffAt,?_⟩
  apply Eventually.of_forall
  intro y
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
  have h : fderiv ℝ A=(fun _ ↦ A) := funext (fun _ ↦ A.hasFDerivAt.fderiv)
  simp [iteratedFDeriv_two_apply,h]

theorem graph_harmonic (S : Finset E) (A : E × E × ℝ →L[ℝ] ℝ) {x : E} (hx : x ∉ S) :
    HarmonicAt (fun y ↦ A (y,pad S y)) x := by
  let L := A.comp (ContinuousLinearMap.inl ℝ E (E × ℝ))
  let R := A.comp ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp (ContinuousLinearMap.inr ℝ E ℝ))
  have he : (fun y ↦ A (y,pad S y))=(L : E → ℝ)+R ∘ potential S := by
    funext y
    change A (y,0,potential S y)=A (y,0,0)+A (0,0,potential S y)
    rw [← map_add]
    simp
  rw [he]
  exact (linear_harmonic L x).add ((potential_harmonic S hx).comp_CLM R)

open Module
theorem harmonic_embedding (S : Finset E) (hn : 2 ≤ finrank ℝ E) :
    ∃ f : E → Fin (2*finrank ℝ E+1) → ℝ,
      ContDiffOn ℝ ∞ f (punctured S) ∧
      (∀ i,HarmonicOnNhd (fun x ↦ f x i) (punctured S)) ∧
      IsProperMap (fun x : punctured S ↦ f x.val) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,Fin (2*finrank ℝ E+1) → ℝ) ∞
        (fun x : punctured S ↦ f x.val) := by
  let T : (E × E × ℝ) ≃L[ℝ] (Fin (2*finrank ℝ E+1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]; omega)
  refine ⟨fun y ↦ T (y,pad S y),T.contDiff.comp_contDiffOn
    (contDiff_id.contDiffOn.prodMk (pad_smooth S)),?_,?_,
    coordinates_embedding _ _ T (pad_smooth S)⟩
  · intro i x hx
    exact graph_harmonic S ((ContinuousLinearMap.proj i).comp T.toContinuousLinearMap) hx
  · exact T.toHomeomorph.isClosedEmbedding.isProperMap.comp
      (proper _ _ (pad_smooth S) (graph_closed S hn))

end ANNS.HarmonicGraph
