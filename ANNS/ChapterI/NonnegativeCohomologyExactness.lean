module

public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # Explicit primitives and the degree-zero endpoint of nonnegative cohomology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.NonnegativeCohomology
open Function

variable {C : ℕ → Type*} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    (δ : ∀ p,C p →ₗ[ℂ] C (p+1)) (hδ : ∀ p x,δ (p+1) (δ p x)=0)

def zeroEquiv : Cohomology δ hδ 0 ≃ₗ[ℂ] cycles δ 0 :=
  Submodule.quotEquivOfEqBot _ rfl

theorem zeroEquiv_classOf (x : cycles δ 0) : zeroEquiv δ hδ (classOf δ hδ 0 x)=x := rfl

theorem primitive_of_subsingleton (p : ℕ) [Subsingleton (Cohomology δ hδ (p+1))]
    (x : C (p+1)) (hx : δ (p+1) x=0) : ∃ y,δ p y=x := by
  let z : cycles δ (p+1) := ⟨x,hx⟩
  have hz : classOf δ hδ (p+1) z=0 := Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := (show z ∈ (boundary δ hδ p).range from (Submodule.Quotient.mk_eq_zero _).mp hz)
  exact ⟨y,congrArg Subtype.val hy⟩

theorem subsingleton_of_primitives (p : ℕ) (h : ∀ x,δ (p+1) x=0 → ∃ y,δ p y=x) :
    Subsingleton (Cohomology δ hδ (p+1)) := by
  have hz : ∀ x : Cohomology δ hδ (p+1),x=0 := by
    intro x
    refine Quotient.inductionOn x ?_
    intro z
    obtain ⟨y,hy⟩ := h z.val z.property
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,Subtype.ext hy⟩
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

variable {D : ℕ → Type*} [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    (ε : ∀ p,D p →ₗ[ℂ] D (p+1)) (hε : ∀ p x,ε (p+1) (ε p x)=0)
    (f : ∀ p,C p →ₗ[ℂ] D p) (hf : ∀ p x,f (p+1) (δ p x)=ε p (f p x))

theorem zeroEquiv_map (x : Cohomology δ hδ 0) :
    zeroEquiv ε hε (cohomologyMap δ hδ ε hε f hf 0 x)=
      cyclesMap δ ε f hf 0 (zeroEquiv δ hδ x) := by
  refine Quotient.inductionOn x (fun _ ↦ rfl)

theorem cyclesMap_zero_bijective (h : Bijective (cohomologyMap δ hδ ε hε f hf 0)) :
    Bijective (cyclesMap δ ε f hf 0) := by
  have he : cyclesMap δ ε f hf 0=(zeroEquiv ε hε).toLinearMap.comp
      ((cohomologyMap δ hδ ε hε f hf 0).comp (zeroEquiv δ hδ).symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change cyclesMap δ ε f hf 0 x=zeroEquiv ε hε (cohomologyMap δ hδ ε hε f hf 0 ((zeroEquiv δ hδ).symm x))
    rw [zeroEquiv_map,LinearEquiv.apply_symm_apply]
  rw [he]
  exact (zeroEquiv ε hε).bijective.comp (h.comp (zeroEquiv δ hδ).symm.bijective)

end ANNS.NonnegativeCohomology
