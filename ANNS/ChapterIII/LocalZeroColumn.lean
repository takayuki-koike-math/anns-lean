module

public import ANNS.ChapterIII.ConnectionDescent
public import ANNS.ChapterIII.ScalarBidegree

/-! # ANNS III.2.19. Sections are exactly the columns of bidegree (0,0). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem scalar_inj : Function.Injective (scalar U) := by
  intro a b h
  apply scalar_ext
  intro z _
  have e := congrArg (evaluate U z) h
  rw [scalar_eval,scalar_eval] at e
  exact (Function.LeftInverse.injective (constant_unit n)) e

theorem zero_form {v : Local U} : v ∈ degree U 0 0 ↔ ∃ a, scalar U a = v := by
  refine ⟨fun hv ↦ ?_,by rintro ⟨a,rfl⟩; exact scalar_degree a⟩
  have h : degree U 0 0 ≤ LinearMap.range (scalar U).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,j,k,rfl⟩
    rw [word_zero,word_zero,one_mul]
    exact ⟨a,rfl⟩
  exact h hv

theorem column_section {v : Column U r} (hv : TypedColumn 0 0 v) :
    ∃! u, sectionColumn U r u = v := by
  choose u hu using fun i ↦ zero_form.mp (hv i)
  refine ⟨u,funext hu,fun w hw ↦ funext (fun i ↦ ?_)⟩
  exact scalar_inj (show scalar U (w i) = _ from (congrFun hw i).trans (hu i).symm)

theorem front_pull (h : Substitution F U V) (g : Functions U r r)
    (a : Local V) (u : Column V r) :
    front (pull h a) (includeM U r g *ᵥ pullC h r u) =
      includeM U r g *ᵥ pullC h r (front a u) := by
  funext i
  simp only [front,mulVec,dotProduct,pullC_apply,map_mul,Finset.mul_sum,includeM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc,← scalar_comm,mul_assoc]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
