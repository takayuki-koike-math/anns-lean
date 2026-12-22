module

public import ANNS.ChapterIII.DualMetricTest
public import ANNS.ChapterIII.DistributionalDolbeault
public import ANNS.ChapterIII.TopHilbertEmbedding
public import ANNS.ChapterIII.LeastNormSolution

/-! # ANNS III.2.111. Transfer of adjoint tests for the maximal weak Dolbeault complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

theorem move_test_pair (v w : Tests P p q) :
    ⟪embed g' h p q (moveTest g g' v),embed g' h p q w⟫_ℂ =
      ⟪embed g h p q v,embed g h p q w⟫_ℂ := by
  rw [embed_inner,embed_inner,l2_symm,l2_symm g h,l2,l2,integral_change g g']
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun x ↦ by
    dsimp only
    rw [moveTest_val,Complex.real_smul,move_point]))

theorem adjoint_test_pair (v : Tests P p (q+1)) (w : Tests P p q) :
    ⟪embed g h p q (testB g h p q v),embed g h p q w⟫_ℂ =
      ⟪embed g h p (q+1) v,embed g h p (q+1) (testD P p q w)⟫_ℂ :=
  ((weak_iff g h _ _).mp (smooth_in_domain g h w) v).symm

theorem move_testB (v : Tests P p (q+1)) :
    testB g' h p q (moveTest g g' v) = moveTest g g' (testB g h p q v) := by
  apply embed_injective g' h p q
  apply ext_inner_right ℂ
  refine (embed_dense g' h p q).induction ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [adjoint_test_pair,move_test_pair,move_test_pair,adjoint_test_pair]
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)

theorem move_pair (he : Dominates g' g) (v : Tests P n q) (u : L2Forms g h n q) :
    ⟪embed g' h n q (moveTest g g' v),changeL2 g h g' he q u⟫_ℂ =
      ⟪embed g h n q v,u⟫_ℂ := by
  refine (embed_dense g h n q).induction ?_ ?_ u
  · rintro _ ⟨w,rfl⟩
    rw [changeL2_apply,move_test_pair]
  · exact isClosed_eq (continuous_const.inner (changeL2 g h g' he q).continuous)
      (continuous_const.inner continuous_id)

theorem change_weak (he : Dominates g' g) {u : L2Forms g h n q}
    {v : L2Forms g h n (q+1)} (hd : (u,v) ∈ (dolbeault g h n q).graph) :
    (changeL2 g h g' he q u,changeL2 g h g' he (q+1) v) ∈
      (dolbeault g' h n q).graph := by
  rw [weak_iff]
  intro a
  rw [← moveTest_back g' g a,move_testB,move_pair,move_pair]
  exact (weak_iff g h _ _).mp hd _

theorem change_closed (he : Dominates g' g) {u : L2Forms g h n q}
    (hu : u ∈ (dolbeault g h n q).ker) :
    changeL2 g h g' he q u ∈ (dolbeault g' h n q).ker := by
  rw [← graph_zero] at hu ⊢
  simpa only [map_zero] using change_weak g h g' he hu

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
