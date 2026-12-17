module

public import ANNS.ChapterIII.LocalConnection

/-! # ANNS III.2.19. One-forms and the zero-order part of a connection. -/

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

theorem one_iff {v : Local U} :
    OneForm v ↔ v ∈ degree U 1 0 ⊔ degree U 0 1 := by
  rw [Submodule.mem_sup]
  exact ⟨by rintro ⟨a,ha,b,hb,e⟩; exact ⟨a,ha,b,hb,e.symm⟩,
    by rintro ⟨a,ha,b,hb,e⟩; exact ⟨a,ha,b,hb,e.symm⟩⟩

theorem OneForm.add {v w : Local U} (hv : OneForm v) (hw : OneForm w) : OneForm (v+w) :=
  one_iff.mpr (Submodule.add_mem _ (one_iff.mp hv) (one_iff.mp hw))

theorem OneForm.right {v w : Local U} (hv : OneForm v) (hw : w ∈ degree U 0 0) :
    OneForm (v*w) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  exact ⟨_,wedge_degree ha hw,_,wedge_degree hb hw,add_mul _ _ _⟩

theorem OneForm.left {v w : Local U} (hv : OneForm v) (hw : w ∈ degree U 0 0) :
    OneForm (w*v) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  exact ⟨_,wedge_degree hw ha,_,wedge_degree hw hb,mul_add _ _ _⟩

theorem one_apply {Γ : Square U r} (hΓ : IsOne Γ) {u : Column U r}
    (hu : TypedColumn 0 0 u) (i : Fin r) : OneForm (operate Γ u i) := by
  refine (d_one (hu i)).add (one_iff.mpr ?_)
  change (∑ j, Γ i j * u j) ∈ _
  exact Submodule.sum_mem _ fun j _ ↦ one_iff.mp ((hΓ i j).right (hu j))

theorem d_unit : d (direction U) 1 = 0 := by
  have h : (1 : Local U) ∈ degree U 0 0 := map_one (scalar U) ▸ scalar_degree 1
  have e := exterior_wedge h 1
  rw [mul_one,mul_one,one_mul,Nat.zero_add,pow_zero,one_smul] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

theorem exterior_basis (i : Fin r) :
    exterior U r (Pi.single i 1) = 0 := by
  funext j
  rw [exterior_apply]
  by_cases h : j = i
  · subst j; exact (congrArg (d (direction U)) (Pi.single_eq_same i _)).trans d_unit
  rw [Pi.single_eq_of_ne h,map_zero]
  rfl

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
