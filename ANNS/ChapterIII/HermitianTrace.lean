module

public import ANNS.ChapterIII.HermitianTangentGram
public import ANNS.ChapterIII.CriticalDivergence
public import ANNS.ChapterI.GreeneOrthonormal

/-! # ANNS III.2.154. A positive Hermitian trace at stationary points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2430000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.GreeneWu ANNS.RiemannianDensity Bundle ComplexGeometry
open scoped Bundle ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

open ANNS.GreeneWu.Beltrami

theorem orthogonal_frame {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (S : R n ≃L[ℝ] Y)
    (e : ∀ u v, inner ℝ (S (J n u)) (S (J n v)) = inner ℝ (S u) (S v))
    {G : Matrix (Fin (2*n)) (Fin (2*n)) ℝ}
    (h : G = Matrix.gram ℝ (tangentFrame S)) (p : G.PosDef) :
    ∃ b : Fin (2*n) → R n,
      (∀ i j, ∑ k, b k i * b k j = G⁻¹ i j) ∧
      (∀ i j, ∑ k, J n (b k) i * J n (b k) j = G⁻¹ i j) := by
  let := FiniteDimensional.of_injective S.symm.toLinearMap S.symm.injective
  have hr : Module.finrank ℝ Y = 2*n := by
    rw [← S.toLinearEquiv.finrank_eq]
    simp [R,ANNS.EllipticLocal.Chart]
  let a := (stdOrthonormalBasis ℝ Y).reindex (finCongr hr)
  refine ⟨pulledBasis a S,inverse_frame a S h p,?_⟩
  have hg : G = Matrix.gram ℝ (tangentFrame ((turn n).trans S)) :=
    h.trans (turned_gram S e).symm
  exact inverse_frame a ((turn n).trans S) hg p

theorem pair_in_frame (x : X) (f : X → ℝ) :
    letI := charted d
    letI := real d
    ∀ [RiemannianBundle (V n (X:=X))]
      [IsContMDiffRiemannianBundle 𝓘(ℝ,R n) ∞ (R n) (V n (X:=X))],
    (∀ u v : V n x, inner ℝ (rot n x u) (rot n x v) = inner ℝ u v) →
    ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f →
    fderiv ℝ (f ∘ (coord d x).symm) (coord d x x) = 0 →
    (chartOp (2*n) x).delta (f ∘ (coord d x).symm) (coord d x x) < 0 →
    PositivePair (f ∘ (coord d x).symm) (coord d x x) := by
  let := charted d
  let := real d
  intro _ _ h s c i
  have ht := (chartAt (R n) x).map_source (mem_chart_source (R n) x)
  obtain ⟨b,q,r⟩ := orthogonal_frame (fromFrame n x) (preserved d x h)
    (center_gram x) (gram_pos ht)
  exact pair_of_delta (good (2*n) x) (coord d x).open_target
    (Beltrami.chart_smooth_on s x) ht c i b q r

end ANNS.ChapterIII.QConvexity.RealModel

