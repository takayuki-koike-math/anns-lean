module

public import ANNS.ChapterIII.SerreTranspose

/-! # ANNS III.2.132. Functorial passage from signed transpose identities to dual cohomology -/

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

local instance : AddCommGroup (closedDual D h j) := (closedDual D h j).addCommGroup
local instance : Module ℂ (closedDual D h j) := (closedDual D h j).module


variable {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (E : ∀ i, G i →ₗ[ℂ] G (i+1)) (s : ∀ i y, E (i+1) (E i y) = 0)
    (i : ℕ) (u : ∀ j i, G i →ₗ[ℂ] StrongDual ℂ (F j))

def Signed : Prop := ∀ j i, ∃ c : ℂ, c ≠ 0 ∧
  ∀ y x, u j (i+1) (E i y) x = c * u (j+1) i y (D j x)

variable (hu : Signed D E u)

def fromSmooth (hu : Signed D E u) : cycles E i →ₗ[ℂ] closedDual D h j :=
  ((u j i).comp (cycles E i).subtype).codRestrict _ (by
    intro z x hx
    cases j with
    | zero =>
      have hz : x = 0 := hx
      subst x
      exact map_zero (u 0 i z.val)
    | succ j =>
      obtain ⟨t,rfl⟩ := hx
      obtain ⟨c,hc,he⟩ := hu j i
      have ht := he z.val t
      rw [show E i z.val = 0 from z.property,map_zero,zero_apply] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left hc)

def smoothComparison (hu : Signed D E u) : Cohomology E s i →ₗ[ℂ] DualGroup D h j :=
  (boundaries E s i).liftQ (((transposeToCycles D h j).range.mkQ).comp
    (fromSmooth D h j E i u hu)) (by
      cases i with
      | zero => exact bot_le
      | succ i =>
        rintro _ ⟨y,rfl⟩
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        obtain ⟨c,_,he⟩ := hu j i
        exact ⟨c • u (j+1) i y,Subtype.ext (ContinuousLinearMap.ext fun x ↦ (he y x).symm)⟩)

theorem smoothComparison_eval (y : cycles E i) (x : cycles (delta D) j) :
    duality D h j (smoothComparison D h j E s i u hu (classOf E s i y))
      (Submodule.Quotient.mk x) = u j i y.val x.val := rfl

end ANNS.ChapterIII.DolbeaultQuotient
