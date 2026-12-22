module

public import ANNS.ChapterIII.CoordinateComplexMaps

/-! # ANNS III.2.114. Successive elimination on a common neighborhood for every closed form -/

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

/-- The open set and the coefficient map work for all closed inputs at once. -/
theorem eliminate_list (I : List (Fin n)) (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,∃ A : E Ω →ₗ[ℂ] E V,
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (E Ω) n p (q+1),C.d Ω u = 0 →
        ∃ v ∈ forms (E V) n p q,C.restrict h u = C.d V v + TensorProduct.map A (project I) u := by
  induction I generalizing Ω with
  | nil =>
    refine ⟨Ω,hx,le_rfl,LinearMap.id,fun _ _ u _ _ ↦ ⟨0,Submodule.zero_mem _,?_⟩⟩
    rw [map_zero,zero_add,C.restrict_self,project,TensorProduct.map_id]
    rfl
  | cons i I ih =>
    obtain ⟨U,hU,⟨c⟩⟩ := window_exists x hx
    obtain ⟨V,hV,h,A,hA⟩ := ih hU
    refine ⟨V,hV,h.trans c.le,A.comp (C.step c i),?_⟩
    intro p q u hu hc
    obtain ⟨v,hv,he⟩ := C.elimination c i hu hc
    obtain ⟨hr,hz⟩ := C.residual c i hu hc
    obtain ⟨w,hw,hd⟩ := hA _ hr hz
    refine ⟨C.restrict h v + w,Submodule.add_mem _ (map_coefficients _ hv) hw,?_⟩
    rw [← C.restrict_trans h c.le,he,map_add,C.restrict_d,hd,map_add,add_assoc,
      project,TensorProduct.map_comp]
    rfl

theorem local_exact (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (E Ω) n p (q+1),C.d Ω u = 0 →
        ∃ v ∈ forms (E V) n p q,C.d V v = C.restrict h u := by
  obtain ⟨V,hV,h,A,hA⟩ := C.eliminate_list Finset.univ.toList hx
  refine ⟨V,hV,h,fun _ _ u hu hc ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := hA u hu hc
  rw [project_positive A hu,add_zero] at he
  exact ⟨v,hv,he.symm⟩

end CoordinateComplex

end ANNS.ChapterIII.LocalDolbeault
