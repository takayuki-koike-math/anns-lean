module

public import ANNS.Foundations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Appendix A.1: the degree-one comparison of the two edges

Only the six entries of the first two diagonals are required. The comparison
uses genuine kernel/range quotients and has the source's minus sign: a bottom
cycle h(u) is sent to the class of -v(u). Exactness is a hypothesis of this
general algebraic lemma, to be proved separately for each actual double complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.DoubleComplexDegreeOne

variable {A B C D E F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

structure Diagram (A B C D E F : Type*)
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] where
  h₀ : A →ₗ[ℂ] B
  v₀ : A →ₗ[ℂ] C
  h₁ : B →ₗ[ℂ] D
  vB : B →ₗ[ℂ] E
  hC : C →ₗ[ℂ] E
  v₁ : C →ₗ[ℂ] F
  h_square : h₁.comp h₀=0
  v_square : v₁.comp v₀=0
  commute : vB.comp h₀=hC.comp v₀

namespace Diagram
variable (K : Diagram A B C D E F)

def bottomCycles : Submodule ℂ B := K.h₁.ker ⊓ K.vB.ker
def topCycles : Submodule ℂ C := K.v₁.ker ⊓ K.hC.ker

local instance : AddCommGroup K.bottomCycles := K.bottomCycles.addCommGroup
local instance : Module ℂ K.bottomCycles := K.bottomCycles.module
local instance : AddCommGroup K.topCycles := K.topCycles.addCommGroup
local instance : Module ℂ K.topCycles := K.topCycles.module
local instance : AddCommGroup K.h₀.ker := K.h₀.ker.addCommGroup
local instance : Module ℂ K.h₀.ker := K.h₀.ker.module
local instance : AddCommGroup K.v₀.ker := K.v₀.ker.addCommGroup
local instance : Module ℂ K.v₀.ker := K.v₀.ker.module

theorem h_square_apply (u : A) : K.h₁ (K.h₀ u)=0 := LinearMap.congr_fun K.h_square u
theorem v_square_apply (u : A) : K.v₁ (K.v₀ u)=0 := LinearMap.congr_fun K.v_square u
theorem commute_apply (u : A) : K.vB (K.h₀ u)=K.hC (K.v₀ u) := LinearMap.congr_fun K.commute u

def bottomBoundary : K.v₀.ker →ₗ[ℂ] K.bottomCycles :=
  (K.h₀.comp K.v₀.ker.subtype).codRestrict _ (fun u ↦ by
    constructor
    · exact K.h_square_apply u.val
    · change K.vB (K.h₀ u.val)=0
      rw [K.commute_apply,u.property,map_zero])

def topBoundary : K.h₀.ker →ₗ[ℂ] K.topCycles :=
  (K.v₀.comp K.h₀.ker.subtype).codRestrict _ (fun u ↦ by
    constructor
    · exact K.v_square_apply u.val
    · change K.hC (K.v₀ u.val)=0
      rw [← K.commute_apply,u.property,map_zero])

abbrev BottomH1 := K.bottomCycles ⧸ K.bottomBoundary.range
abbrev TopH1 := K.topCycles ⧸ K.topBoundary.range

def horizontalSection : K.h₀.range →ₗ[ℂ] A :=
  Classical.choose (K.h₀.rangeRestrict.exists_rightInverse_of_surjective K.h₀.range_rangeRestrict)

theorem horizontalSection_apply (y : K.h₀.range) : K.h₀ (K.horizontalSection y)=y.val :=
  congrArg Subtype.val (LinearMap.congr_fun
    (Classical.choose_spec (K.h₀.rangeRestrict.exists_rightInverse_of_surjective K.h₀.range_rangeRestrict)) y)

variable (hH : K.h₀.range=K.h₁.ker)

def bottomToRange : K.bottomCycles →ₗ[ℂ] K.h₀.range :=
  K.bottomCycles.subtype.codRestrict _ (fun x ↦ by rw [hH]; exact x.property.1)

def liftBottom : K.bottomCycles →ₗ[ℂ] A := K.horizontalSection.comp (K.bottomToRange hH)

theorem liftBottom_apply (x : K.bottomCycles) : K.h₀ (K.liftBottom hH x)=x.val :=
  K.horizontalSection_apply _

def comparisonCycles : K.bottomCycles →ₗ[ℂ] K.topCycles :=
  ((-K.v₀).comp (K.liftBottom hH)).codRestrict _ (fun x ↦ by
    constructor
    · change K.v₁ (-K.v₀ (K.liftBottom hH x))=0
      rw [map_neg,K.v_square_apply,neg_zero]
    · change K.hC (-K.v₀ (K.liftBottom hH x))=0
      rw [map_neg,← K.commute_apply,K.liftBottom_apply]
      exact neg_eq_zero.mpr x.property.2)

theorem comparisonCycles_boundary (u : K.v₀.ker) :
    K.comparisonCycles hH (K.bottomBoundary u) ∈ K.topBoundary.range := by
  let x := K.bottomBoundary u
  let w := u.val-K.liftBottom hH x
  have hw : w ∈ K.h₀.ker := by
    change K.h₀ (u.val-K.liftBottom hH x)=0
    rw [map_sub,K.liftBottom_apply]
    exact sub_self _
  refine ⟨⟨w,hw⟩,?_⟩
  apply Subtype.ext
  change K.v₀ (u.val-K.liftBottom hH x)= -K.v₀ (K.liftBottom hH x)
  rw [map_sub,u.property,zero_sub]

def comparison : K.BottomH1 →ₗ[ℂ] K.TopH1 :=
  K.bottomBoundary.range.mapQ K.topBoundary.range (K.comparisonCycles hH) (by
    rintro _ ⟨u,rfl⟩
    exact K.comparisonCycles_boundary hH u)

theorem comparison_injective : Injective (K.comparison hH) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨x,rfl⟩ := K.bottomBoundary.range.mkQ_surjective q
  have hx : K.comparisonCycles hH x ∈ K.topBoundary.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  obtain ⟨u,hu⟩ := hx
  have hu' : K.v₀ u.val= -K.v₀ (K.liftBottom hH x) := congrArg Subtype.val hu
  have hw : K.liftBottom hH x+u.val ∈ K.v₀.ker := by
    change K.v₀ (K.liftBottom hH x+u.val)=0
    rw [map_add,hu',add_neg_cancel]
  change (Submodule.Quotient.mk x : K.BottomH1)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨K.liftBottom hH x+u.val,hw⟩,?_⟩
  apply Subtype.ext
  change K.h₀ (K.liftBottom hH x+u.val)=x.val
  rw [map_add,K.liftBottom_apply,u.property,add_zero]

theorem comparison_surjective (hV : K.v₀.range=K.v₁.ker) : Surjective (K.comparison hH) := by
  intro q
  obtain ⟨y,rfl⟩ := K.topBoundary.range.mkQ_surjective q
  have hy : y.val ∈ K.v₀.range := by rw [hV]; exact y.property.1
  obtain ⟨u,hu⟩ := hy
  have hx : -K.h₀ u ∈ K.bottomCycles := by
    constructor
    · change K.h₁ (-K.h₀ u)=0
      rw [map_neg,K.h_square_apply,neg_zero]
    · change K.vB (-K.h₀ u)=0
      rw [map_neg,K.commute_apply,hu]
      exact neg_eq_zero.mpr y.property.2
  let x : K.bottomCycles := ⟨-K.h₀ u,hx⟩
  refine ⟨Submodule.Quotient.mk x,?_⟩
  apply (Submodule.Quotient.eq _).mpr
  have hw : -K.liftBottom hH x-u ∈ K.h₀.ker := by
    change K.h₀ (-K.liftBottom hH x-u)=0
    rw [map_sub,map_neg,K.liftBottom_apply]
    change -(-K.h₀ u)-K.h₀ u=0
    simp
  refine ⟨⟨-K.liftBottom hH x-u,hw⟩,?_⟩
  apply Subtype.ext
  change K.v₀ (-K.liftBottom hH x-u)= -K.v₀ (K.liftBottom hH x)-y.val
  rw [map_sub,map_neg,hu]

def comparisonEquiv (hV : K.v₀.range=K.v₁.ker) : K.BottomH1 ≃ₗ[ℂ] K.TopH1 :=
  LinearEquiv.ofBijective (K.comparison hH)
    ⟨K.comparison_injective hH,K.comparison_surjective hH hV⟩

theorem comparison_representative (x : K.bottomCycles) (u : A) (hu : K.h₀ u=x.val)
    (y : K.topCycles) (hy : y.val= -K.v₀ u) :
    K.comparison hH (Submodule.Quotient.mk x)=Submodule.Quotient.mk y := by
  apply (Submodule.Quotient.eq _).mpr
  have hw : u-K.liftBottom hH x ∈ K.h₀.ker := by
    change K.h₀ (u-K.liftBottom hH x)=0
    rw [map_sub,hu,K.liftBottom_apply,sub_self]
  refine ⟨⟨u-K.liftBottom hH x,hw⟩,?_⟩
  apply Subtype.ext
  change K.v₀ (u-K.liftBottom hH x)= -K.v₀ (K.liftBottom hH x)-y.val
  rw [map_sub,hy]
  abel

end Diagram
end ANNS.DoubleComplexDegreeOne
