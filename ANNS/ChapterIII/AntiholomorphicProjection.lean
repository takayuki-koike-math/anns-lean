module

public import ANNS.ChapterIII.InsertionSigns
public import ANNS.ChapterIII.BladeBidegree
public import ANNS.ChapterIII.Formula93

/-! # ANNS III.2.114. Projecting away the factors d z-bar one at a time -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Bidegree.FiberHodge TensorProduct Positivity
variable {M N B : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup B] [Module ℂ B]

def omitLetter (i : Fin n) : Module.End ℂ (Alg n) := (ca i).comp (ea i)

theorem omit_hit {S : Idx n} (hi : anti i ∈ S) :
    omitLetter i (blade S) = 0 := by
  rw [omitLetter,LinearMap.comp_apply,ea,create_apply,repeated hi,map_zero]

theorem omit_miss {S : Idx n} (hi : anti i ∉ S) :
    omitLetter i (blade S) = blade S := drop_prepend hi

def project : List (Fin n) → Module.End ℂ (Alg n)
  | [] => LinearMap.id
  | i :: is => (project is).comp (omitLetter i)

theorem project_kills (I : List (Fin n)) (S : Idx n) (hi : i ∈ I) (hs : anti i ∈ S) :
    project I (blade S) = 0 := by
  induction I with
  | nil => simp at hi
  | cons j I ih =>
    rw [project,LinearMap.comp_apply]
    by_cases h : anti j ∈ S
    · rw [omit_hit h,map_zero]
    rw [omit_miss h]
    exact ih ((List.mem_cons.mp hi).resolve_left (by rintro rfl;exact h hs))

theorem project_positive (A : M →ₗ[ℂ] N) {u : Field M n} (hu : u ∈ forms M n p (q+1)) :
    TensorProduct.map A (project (Finset.univ : Finset (Fin n)).toList) u = 0 := by
  rw [← formula_93 hu]
  simp only [map_sum]
  refine Finset.sum_eq_zero (fun J _ ↦ Finset.sum_eq_zero (fun K _ ↦ ?_))
  have hm : anti (K 0) ∈ code J K := (mem_code_iff _ _ _).mpr
    ⟨Fin.natAdd p 0,join_right J K 0⟩
  rw [map_tmul,monomial_basis]
  change A _ ⊗ₜ[ℂ] project _ (blade (code J K)) = 0
  rw [project_kills _ _ (by simp) hm,tmul_zero]

end ANNS.ChapterIII.LocalDolbeault
