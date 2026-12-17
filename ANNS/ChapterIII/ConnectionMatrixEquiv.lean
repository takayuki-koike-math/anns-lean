module

public import ANNS.ChapterIII.ConnectionOneForms
public import ANNS.ChapterIII.LocalSectionConnection
public import ANNS.ChapterIII.ConnectionGauge

/-! # ANNS III.2.19. Equivalence of the operator and matrix descriptions, starting with sections. -/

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

namespace Operator

def ofMatrix (Γ : Square U r) (hΓ : IsOne Γ) : Operator U r where
  D := (operate Γ).comp (sectionColumn U r)
  one u := one_apply hΓ (u := sectionColumn U r u) (fun i ↦ scalar_degree (u i))
  leibniz a u := by
    rw [LinearMap.comp_apply,section_mul,connection_leibniz hΓ]; rfl

theorem matrix_ofMatrix (Γ : Square U r) (hΓ : IsOne Γ) :
    (ofMatrix Γ hΓ).matrix = Γ := by
  ext i j
  change operate Γ (sectionColumn U r (Pi.single j 1)) i = Γ i j
  rw [section_basis,operate_apply,exterior_basis,zero_add,Matrix.mulVec_single_one]
  rfl

theorem ext {B C : Operator U r} (h : B.matrix = C.matrix) : B = C := by
  have e : B.D = C.D := LinearMap.ext fun u ↦ by rw [B.local_formula,h,C.local_formula]
  cases B
  cases C
  congr

def matrixEquiv (U : Opens (H n)) (r : ℕ) : Operator U r ≃ {Γ : Square U r // IsOne Γ} where
  toFun B := ⟨B.matrix,B.one_matrix⟩
  invFun Γ := ofMatrix Γ.val Γ.property
  left_inv _ := ext (matrix_ofMatrix _ _)
  right_inv _ := Subtype.ext (matrix_ofMatrix _ _)

def extend (B : Operator U r) : Module.End ℂ (Column U r) := operate B.matrix

theorem extend_section (B : Operator U r) (s : Sections U r) :
    B.extend (sectionColumn U r s) = B.D s := (B.local_formula _).symm

theorem square (B : Operator U r) (v : Column U r) :
    B.extend (B.extend v) = curvature B.matrix *ᵥ v := formula_146 B.one_matrix v

end Operator

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
