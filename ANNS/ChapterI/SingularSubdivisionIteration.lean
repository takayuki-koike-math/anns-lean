module

public import ANNS.ChapterI.SingularSubdivisionOperators
public import ANNS.ChapterI.SubdivisionAffineEvaluation

/-! # Iterated singular subdivision is actual evaluated affine subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SingularSubdivision

open SimplicialChains SmallSingular SubdivisionUniversal
universe u
variable (X : Type u) [TopologicalSpace X]

theorem subdivision_evaluation (n k : ℕ) (s : (singular X) _⦋n⦌)
    (x : VertexTuples.Chains (Vertex.{u} n) k) :
    subdivision X k (pushforward (evaluation X s) k x)=
      pushforward (evaluation X s) k (VertexTuples.subdivision (Vertex.{u} n) (center n) k x) := by
  have h : (subdivision X k).comp (pushforward (evaluation X s) k)=
      (pushforward (evaluation X s) k).comp (VertexTuples.subdivision (Vertex.{u} n) (center n) k) := by
    apply SimplicialChains.linearMap_ext
    intro v
    change subdivision X k (pushforward (evaluation X s) k
      (generator (VertexTuples.simplicial (Vertex.{u} n)) v))=_
    rw [pushforward_generator,subdivision_generator,evaluation_affine,pushforward_comp,
      VertexTuples.pushforward_subdivision (affine v) (center k) (center n) (affine_center v),
      universal_affine]
    rfl
  exact congrArg (fun f : VertexTuples.Chains (Vertex.{u} n) k →ₗ[ℤ] Chains X k ↦ f x) h

theorem correction_evaluation (n k : ℕ) (s : (singular X) _⦋n⦌)
    (x : VertexTuples.Chains (Vertex.{u} n) k) :
    correction X k (pushforward (evaluation X s) k x)=
      pushforward (evaluation X s) (k+1) (VertexTuples.correction (Vertex.{u} n) (center n) k x) := by
  have h : (correction X k).comp (pushforward (evaluation X s) k)=
      (pushforward (evaluation X s) (k+1)).comp (VertexTuples.correction (Vertex.{u} n) (center n) k) := by
    apply SimplicialChains.linearMap_ext
    intro v
    change correction X k (pushforward (evaluation X s) k
      (generator (VertexTuples.simplicial (Vertex.{u} n)) v))=_
    rw [pushforward_generator,correction_generator,evaluation_affine,pushforward_comp,
      VertexTuples.pushforward_correction (affine v) (center k) (center n) (affine_center v),
      universal_affine]
    rfl
  exact congrArg (fun f : VertexTuples.Chains (Vertex.{u} n) k →ₗ[ℤ] Chains X (k+1) ↦ f x) h

theorem subdivision_pow_generator (n N : ℕ) (s : (singular X) _⦋n⦌) :
    ((subdivision X n)^N) (generator (singular X) s)=
      pushforward (evaluation X s) n
        (((VertexTuples.subdivision (Vertex.{u} n) (center n) n)^N) (universal n)) := by
  induction N with
  | zero => simpa only [pow_zero,one_apply_eq_self] using (evaluation_universal X s).symm
  | succ N ih =>
    rw [pow_succ' (subdivision X n) N,
      pow_succ' (VertexTuples.subdivision (Vertex.{u} n) (center n) n) N]
    simp only [mul_apply_eq_comp]
    rw [ih,subdivision_evaluation]

end ANNS.SingularSubdivision
