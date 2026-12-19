module

public import ANNS.ChapterIII.CoordinateComplex

/-! # ANNS III.2.114. Restriction is a cochain map and one elimination preserves cocycles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open TensorProduct FiberHodge
variable {E : Opens (H n) → Type} [∀ Ω,AddCommGroup (E Ω)] [∀ Ω,Module ℂ (E Ω)]

namespace CoordinateComplex

variable (C : CoordinateComplex E)

abbrev d (Ω : Opens (H n)) := derive .anti (C.D Ω)

def restrict (h : V ≤ Ω) : Field (E Ω) n →ₗ[ℂ] Field (E V) n :=
  TensorProduct.map (C.res h) LinearMap.id

theorem restrict_self (u : Field (E Ω) n) : C.restrict (le_refl Ω) u = u := by
  rw [restrict,C.id,TensorProduct.map_id]
  rfl

theorem restrict_trans (h₁ : U ≤ V) (h₂ : V ≤ Ω) (u : Field (E Ω) n) :
    C.restrict h₁ (C.restrict h₂ u) = C.restrict (h₁.trans h₂) u := by
  induction u using TensorProduct.inductionOn with
  | tmul x v => simp only [restrict,map_tmul,LinearMap.id_apply,C.trans]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem restrict_d (h : V ≤ Ω) (u : Field (E Ω) n) :
    C.restrict h (C.d Ω u) = C.d V (C.restrict h u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x v => simp only [d,restrict,map_tmul,LinearMap.id_apply,derive_simple,map_sum,C.natural]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

def step (c : Window Ω V) (i : Fin n) : E Ω →ₗ[ℂ] E V :=
  C.res c.le - (C.lift c i).comp (C.D Ω i)

theorem elimination (c : Window Ω V) (i : Fin n) {u : Field (E Ω) n}
    (hu : u ∈ forms (E Ω) n p (q+1)) (hc : C.d Ω u = 0) :
    ∃ v ∈ forms (E V) n p q, C.restrict c.le u =
      C.d V v + TensorProduct.map (C.step c i) (omitLetter i) u := by
  have h := (C.eliminate c i).identity _ _ _ _ u
  unfold d at hc
  rw [hc,map_zero,add_zero] at h
  exact ⟨_,contract_degree i (C.lift c i) hu,h.symm⟩

theorem residual (c : Window Ω V) (i : Fin n) {u : Field (E Ω) n}
    (hu : u ∈ forms (E Ω) n p (q+1)) (hc : C.d Ω u = 0) :
    TensorProduct.map (C.step c i) (omitLetter i) u ∈ forms (E V) n p (q+1) ∧
      C.d V (TensorProduct.map (C.step c i) (omitLetter i) u) = 0 := by
  obtain ⟨v,hv,he⟩ := C.elimination c i hu hc
  rw [← sub_eq_iff_eq_add'.mpr he]
  refine ⟨Submodule.sub_mem _ (map_coefficients _ hu) (anti_shift _ hv),?_⟩
  rw [map_sub,← C.restrict_d,hc,map_zero,C.square,sub_zero]

end CoordinateComplex

end ANNS.ChapterIII.LocalDolbeault
