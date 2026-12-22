module

public import ANNS.ChapterIII.DolbeaultQuotient
public import ANNS.ChapterI.FrechetCohomologyDuality

/-! # ANNS III.2.132. Duals of the actual quotient, also in degree zero -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

/-- Continuous functionals that kill all boundaries. Signs on the transpose are immaterial. -/
def closedDual : Submodule ℂ (StrongDual ℂ (F j)) where
  carrier := {T | ∀ x ∈ boundaries (delta D) (square D h) j, T x.val = 0}
  add_mem' := fun hu hv x hx ↦ by rw [add_apply,hu x hx,hv x hx,zero_add]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c _ hu x hx ↦ by rw [smul_apply,hu x hx,smul_zero]

local instance : AddCommGroup (closedDual D h j) := (closedDual D h j).addCommGroup
local instance : Module ℂ (closedDual D h j) := (closedDual D h j).module

def transposeToCycles : StrongDual ℂ (F (j+1)) →ₗ[ℂ] closedDual D h j :=
  (ContinuousLinearMap.precomp ℂ (D j)).toLinearMap.codRestrict _ (by
    intro T x _
    change T (D j x.val) = 0
    rw [show D j x.val = 0 from x.property,map_zero])

abbrev DualGroup := closedDual D h j ⧸ (transposeToCycles D h j).range

def restriction : closedDual D h j →ₗ[ℂ] StrongDual ℂ (Group D h j) where
  toFun T := (boundaries (delta D) (square D h) j).liftQL
    (T.val.comp (cycles (delta D) j).subtypeL) (fun x hx ↦ T.property x hx)
  map_add' T U := by
    ext a
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  map_smul' c T := by
    ext a
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl

def duality : DualGroup D h j →ₗ[ℂ] StrongDual ℂ (Group D h j) :=
  (transposeToCycles D h j).range.liftQ (restriction D h j) (by
    rintro _ ⟨T,rfl⟩
    apply ContinuousLinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change T (D j x.val) = 0
    rw [show D j x.val = 0 from x.property,map_zero])

theorem duality_apply (T : closedDual D h j) (x : cycles (delta D) j) :
    duality D h j (Submodule.Quotient.mk T) (Submodule.Quotient.mk x) = T.val x.val := rfl

variable [∀ n, PolynormableSpace ℂ (F n)]

theorem duality_surjective : Surjective (duality D h j) := by
  intro L
  let R := L.comp (quotient D h j)
  obtain ⟨T,hT⟩ := StrongDual.exists_extension (cycles (delta D) j) R
  have ht : T ∈ closedDual D h j := by
    intro x hx
    rw [hT x]
    change L (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]
  refine ⟨Submodule.Quotient.mk ⟨T,ht⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact hT x

end ANNS.ChapterIII.DolbeaultQuotient
