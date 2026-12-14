module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-! # The integer boundary calculation in ANNS I.7.19(ii)(iii)

The bases are (e12,e23,e31) and (v1,v2,v3), in precisely the Appendix's order.
The cycle and boundary submodules and the quotient in degree zero are computed,
with explicit integer linear equivalences, rather than dimension counts alone.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.TriangleBoundary

abbrev Chains := Fin 3 → ℤ

def boundary : Chains →ₗ[ℤ] Chains where
  toFun x := ![-x 0 + x 2, x 0 - x 1, x 1 - x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem boundary_apply (x : Chains) : boundary x = ![-x 0+x 2,x 0-x 1,x 1-x 2] := rfl

def boundaryMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![-1,0,1; 1,-1,0; 0,1,-1]

theorem boundary_matrix (x : Chains) : boundaryMatrix.mulVec x = boundary x := by
  ext i
  fin_cases i <;> simp [boundaryMatrix,Matrix.mulVec,boundary,Matrix.vecHead,Matrix.vecTail,sub_eq_add_neg]

theorem boundary_basis (i : Fin 3) :
    boundary (Pi.single i 1) = Pi.single (i+1) 1 - Pi.single i 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [boundary,Pi.single_apply]

def augmentation : Chains →ₗ[ℤ] ℤ where
  toFun x := x 0+x 1+x 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

theorem augmentation_boundary : augmentation.comp boundary = 0 := by
  apply LinearMap.ext
  intro x
  change (-x 0+x 2)+(x 0-x 1)+(x 1-x 2)=0
  ring

theorem mem_ker_boundary (x : Chains) : x ∈ boundary.ker ↔ x 0=x 1 ∧ x 1=x 2 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := congrArg (fun y : Chains ↦ y 1) h
    have h2 := congrArg (fun y : Chains ↦ y 2) h
    change x 0-x 1=0 at h1
    change x 1-x 2=0 at h2
    exact ⟨sub_eq_zero.mp h1,sub_eq_zero.mp h2⟩
  · rintro ⟨h1,h2⟩
    ext i
    fin_cases i <;> simp [boundary,h1,h2]

def cycleEquiv : boundary.ker ≃ₗ[ℤ] ℤ where
  toFun x := x.val 0
  invFun z := ⟨fun _ ↦ z,(mem_ker_boundary _).mpr ⟨rfl,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (mem_ker_boundary x.val).mp x.property
    ext i
    fin_cases i <;> simp [hx.1,hx.2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_boundary : boundary.range = augmentation.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact congr($(augmentation_boundary) x)
  · intro y hy
    have hz : y 0+y 1+y 2=0 := hy
    refine ⟨![0,-y 1,y 0],?_⟩
    ext i
    fin_cases i <;> simp [boundary]
    omega

theorem mem_range_boundary (x : Chains) : x ∈ boundary.range ↔ x 0+x 1+x 2=0 := by
  rw [range_boundary]
  rfl

def boundaryEquiv : boundary.range ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.val 0,x.val 1]
  invFun z := ⟨![z 0,z 1,-z 0-z 1], (mem_range_boundary _).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (mem_range_boundary x.val).mp x.property
    ext i
    fin_cases i <;> simp
    omega
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem augmentation_surjective : Surjective augmentation := by
  intro z
  exact ⟨![z,0,0],by simp [augmentation]⟩

/-- H_0 is computed as the actual quotient of vertex chains by edge boundaries. -/
def homologyZeroEquiv : (Chains ⧸ boundary.range) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEq _ _ range_boundary).trans
    (LinearMap.quotKerEquivOfSurjective augmentation augmentation_surjective)

/-- There are no two-dimensional faces; H_1 is therefore the explicit cycle module. -/
def homologyOneEquiv : boundary.ker ≃ₗ[ℤ] ℤ := cycleEquiv

theorem homologyZeroEquiv_mk (x : Chains) :
    homologyZeroEquiv (Submodule.Quotient.mk x) = x 0+x 1+x 2 := rfl

end ANNS.TriangleBoundary
