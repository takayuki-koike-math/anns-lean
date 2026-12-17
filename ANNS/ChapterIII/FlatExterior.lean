module

public import ANNS.ChapterIII.FormColumns

/-! # ANNS III.2.17. The extra term for d and its disappearance in flat frames. -/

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

def exterior (U : Opens (H n)) (r : ℕ) : Module.End ℂ (Column U r) :=
  component U r .hol + component U r .anti

theorem exterior_apply (v : Column U r) (i : Fin r) :
    exterior U r v i = d (direction U) (v i) := rfl

def errorTerm (g : Entries U r s) (v : Column U s) : Column U r := fun i ↦
  ∑ j, (differentialWedge .hol (g i j) (v j) + differentialWedge .anti (g i j) (v j))

/-- The difference is the column (dg) ∧ η in the new coordinates. -/
theorem exterior_transform (h : Substitution F U V) (g : Entries U r s) (v : Column V s) :
    exterior U r (act h g v) = errorTerm g (fun j ↦ h.pullForm (v j)) +
      act h g (exterior V s v) := by
  funext i
  simp only [exterior,LinearMap.add_apply,Pi.add_apply,transform,map_add,errorTerm,
    Finset.sum_add_distrib]
  abel

def Flat (g : Entries U r s) : Prop :=
  ∀ i j, ∀ z ∈ U, ∀ᶠ y in 𝓝 z, (g i j).val y = (g i j).val z

theorem flat_zero {g : Entries U r s} (hg : Flat g) (i : Fin r) (j : Fin s)
    (t : Side) (k : Fin n) : partialOp (direction U) t k (g i j) = 0 := by
  apply scalar_ext
  intro x hx
  have he : (g i j).val =ᶠ[𝓝 x] Function.const _ ((g i j).val x) := hg i j x hx
  cases t
  · rw [partial_hol _ _ hx,D,he.fderiv_eq,fderiv_const]
    simp
  · rw [partial_anti _ _ hx,Db,he.fderiv_eq,fderiv_const]
    simp

theorem flat_transform (h : Substitution F U V) {g : Entries U r s} (hg : Flat g)
    (v : Column V s) : exterior U r (act h g v) = act h g (exterior V s v) := by
  rw [exterior_transform]
  have he : errorTerm g (fun j ↦ h.pullForm (v j)) = 0 := by
    funext i
    simp [errorTerm,wedge_apply,flat_zero hg,zero_times]
  rw [he,zero_add]

end ANNS.ChapterIII.Bidegree.WithFrame
