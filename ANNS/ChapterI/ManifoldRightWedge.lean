module

public import ANNS.ChapterI.ManifoldWedgeCurrents
public import ANNS.ChapterI.ScalarWedgeIdentities

/-! # Both signed wedge evaluations in Remark I.8.22

The right product has the same ordered output slots as the left product.
The evaluation lemma verifies pointwise that it really is the opposite
shuffle product, with just a cast of the total arity.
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

namespace ANNS.ManifoldFormMaps
open ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p q : ℕ}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instRightModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instRightModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instRightModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instRightFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable (α : Section (E := E) (M := M) p)
    (hα : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) α) (A.chart j).target)
    (K : CompactExhaustion M)


local instance instRWTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instRWTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instRWTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

def testRightWedge (f : (A.formCover (Fin q)).TestSpace K) :
    (A.formCover (Fin (p+q))).TestSpace K :=
  ((-1 : ℂ)^(p*q)) • testWedge A α hα K f

theorem testRightWedge_continuous :
    Continuous (testRightWedge (q := q) A α hα K) :=
  ((A.formCover (Fin (p+q))).testSpace_continuous_const_smul K ((-1 : ℂ)^(p*q))).comp
    (testWedge (q := q) A α hα K).continuous

theorem testRightWedge_apply (f : (A.formCover (Fin q)).TestSpace K)
    (x : M) (v : Fin (p+q) → TangentSpace 𝓘(ℝ,E) x) :
    scalarForm A (testRightWedge A α hα K f).val x v =
      ScalarExteriorProduct.wedge (scalarForm A f.val x) (α x)
        (v ∘ finCongr (Nat.add_comm q p)) := by
  change scalarEvaluation A x v (((-1 : ℂ)^(p*q)) • (testWedge A α hα K f).val)=_
  rw [map_smul,scalarEvaluation_apply,testWedge_scalarForm]
  change (-1 : ℂ)^(p*q) * ScalarExteriorProduct.wedge (α x) (scalarForm A f.val x) v=_
  rw [ScalarExteriorProduct.wedge_comm,ScalarExteriorProduct.sign_cancel]

/-- The right-hand exponent is p(n-p), where n=p+q+k. -/
theorem currentWedge_right (k : ℕ) (T : StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K))
    (f : (A.formCover (Fin q)).TestSpace K) :
    currentWedge A α hα K k T f =
      (-1 : ℂ)^(p*(p+q+k-p))*T (testRightWedge A α hα K f) := by
  rw [currentWedge_apply,testRightWedge,map_smul,
    show p+q+k-p=k+q by omega,Nat.mul_add,pow_add,mul_assoc]
  change _= (-1 : ℂ)^(p*k)*((-1 : ℂ)^(p*q)*((-1 : ℂ)^(p*q)*T (testWedge A α hα K f)))
  rw [ScalarExteriorProduct.sign_cancel]

theorem currentWedge_anns (n k : ℕ) (h : n=p+q+k)
    (T : StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K))
    (f : (A.formCover (Fin q)).TestSpace K) :
    currentWedge A α hα K k T f=(-1 : ℂ)^(p*k)*T (testWedge A α hα K f) ∧
    currentWedge A α hα K k T f=(-1 : ℂ)^(p*(n-p))*T (testRightWedge A α hα K f) := by
  subst n
  exact ⟨currentWedge_apply A α hα K k T f,currentWedge_right A α hα K k T f⟩

end ANNS.ManifoldFormMaps
