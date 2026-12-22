module

public import ANNS.ChapterIII.TensorStokes
public import ANNS.ChapterIII.GradedLeibniz
public import ANNS.ChapterIII.CurrentWeights

/-! # ANNS III.2.100. Smooth forms act on compactly supported tests by the wedge product of III.2.19 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}

open WithFrame WithFrame.Connection

theorem multiply_exists (α : Local Ω) (η : Field (Test Ω) n) :
    ∃ θ, includeForm Ω θ = α * includeForm Ω η := by
  induction α using TensorProduct.inductionOn with
  | tmul a w =>
    induction η using TensorProduct.inductionOn with
    | tmul φ v =>
      refine ⟨weighted a.val a.property.1 φ ⊗ₜ[ℂ] (w*v),?_⟩
      rw [includeForm_pure,includeForm_pure,wedge_simple]
      rfl
    | add u v hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨y,hy⟩ := hv
      exact ⟨x+y,by rw [map_add,map_add,mul_add,hx,hy]⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add,add_mul,hx,hy]⟩

def multiply (α : Local Ω) (η : Field (Test Ω) n) : Field (Test Ω) n :=
  (multiply_exists α η).choose

theorem include_multiply (α : Local Ω) (η : Field (Test Ω) n) :
    includeForm Ω (multiply α η) = α * includeForm Ω η :=
  (multiply_exists α η).choose_spec

theorem include_ev (η : Field (Test Ω) n) (x : H n) :
    Bidegree.evaluate Ω x (includeForm Ω η) = ev x η := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w => rw [includeForm_pure,evaluate_basic,ev_simple]; rfl
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add]

theorem ev_multiply (α : Local Ω) (η : Field (Test Ω) n) (x : H n) :
    ev x (multiply α η) = Bidegree.evaluate Ω x α * ev x η := by
  rw [← include_ev,include_multiply,wedge_eval,include_ev]

theorem ev_zero (η : Field (Test Ω) n) {x : H n} (hx : x ∉ Ω) : ev x η = 0 := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w => rw [ev_simple,show φ x = 0 from φ.zero_on_compl hx,zero_smul]
  | add u v hu hv => rw [map_add,hu,hv,add_zero]

end ANNS.ChapterIII.Bidegree.Frame
