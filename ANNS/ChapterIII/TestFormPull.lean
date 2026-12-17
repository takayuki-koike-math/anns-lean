module

public import ANNS.ChapterIII.WeightedSubstitution

/-! # ANNS III.1, (125). Smooth test forms, functorial pullback and the Dolbeault operations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

open MeasureTheory

open Substitution

theorem test_exists (h : Biholomorphic F G U V) :
    ∃ P : Field (Test V) m →ₗ[ℂ] Field (Test U) n, ∀ w,
      includeForm U (P w) = (from_chart h).pullForm (includeForm V w) := by
  have hs (g : H n → ℂ) (hg : ContDiffOn ℝ ∞ g U) (a : Test V) :
      ∃ b : Test U, ∀ y : U, (testTable U).eval y b =
        g y * (testTable V).eval ⟨F y,h.map y.property⟩ a :=
    ⟨Transport.testCLM h hg a,fun y ↦ Transport.testCLM_apply h hg a y.property⟩
  obtain ⟨P,hP⟩ := (from_chart h).substitute _ _ hs
  refine ⟨P,fun w ↦ evaluate_ext fun y hy ↦ ?_⟩
  rw [pullForm_apply _ _ hy]
  exact (includeForm_apply _ ⟨y,hy⟩).trans ((hP w ⟨y,hy⟩).trans
    (congrArg (back (hol F y)) (includeForm_apply w ⟨F y,h.map hy⟩).symm))

def pullTest (h : Biholomorphic F G U V) : Field (Test V) m →ₗ[ℂ] Field (Test U) n :=
  (test_exists h).choose

theorem include_pullTest (h : Biholomorphic F G U V) (w : Field (Test V) m) :
    includeForm U (pullTest h w) = (from_chart h).pullForm (includeForm V w) :=
  (test_exists h).choose_spec w

theorem pullTest_apply (h : Biholomorphic F G U V) (w : Field (Test V) m) (hx : x ∈ U) :
    evaluate U x (includeForm U (pullTest h w)) = back (hol F x) (evaluate V (F x) (includeForm V w)) := by
  rw [include_pullTest,pullForm_apply _ _ hx]

theorem pullTest_type (h : Biholomorphic F G U V) (w : Field (Test V) m) :
    pullTest h w ∈ forms (Test U) n p q ↔ w ∈ forms (Test V) m p q := by
  rw [← includeForm_type,include_pullTest,pullForm_iff h,includeForm_type]

theorem pullTest_cancel (h : Biholomorphic F G U V) (v : Field (Test U) n) :
    pullTest h (pullTest h.symm v) = v := by
  apply includeForm_injective
  rw [include_pullTest,include_pullTest,pullForm_cancel h]

theorem formula_125_tests (h : Biholomorphic F G U V) (s : Side) (w : Field (Test V) m) :
    pullTest h (onTests V s w) = onTests U s (pullTest h w) := by
  apply includeForm_injective
  rw [include_pullTest,includeForm_derivative,formula_125,includeForm_derivative,include_pullTest]

theorem pullTest_pure (h : Biholomorphic F G U V) (φ : Test V) (v : Alg m) (hx : x ∈ U) :
    evaluate U x (includeForm U (pullTest h (φ ⊗ₜ[ℂ] v))) = φ (F x) • back (hol F x) v := by
  rw [pullTest_apply h _ hx,includeForm_pure,evaluate_basic,map_smul]
  rfl

end ANNS.ChapterIII.Bidegree
