module

public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # The actual nonnegative mapping fiber

The degree-zero term uses the zero module in the missing degree -1. Thus
acyclicity detects injectivity in degree zero as well as all higher degrees.
The two coefficient complexes may live in different universes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.NonnegativeMappingFiber
open ANNS.NonnegativeCohomology
universe u v

abbrev Previous (C : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | p+1 => C p

instance previousAdd {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] (p : ℕ) :
    AddCommGroup (Previous C p) := by cases p <;> dsimp [Previous] <;> infer_instance

instance previousModule {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)] (p : ℕ) :
    Module ℂ (Previous C p) := by cases p <;> dsimp [Previous] <;> infer_instance

variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    (δ : ∀ p,C p →ₗ[ℂ] C (p+1)) (hδ : ∀ p x,δ (p+1) (δ p x)=0)

def previousD : (p : ℕ) → Previous C p →ₗ[ℂ] C p
  | 0 => 0
  | p+1 => δ p

include hδ in
theorem previousD_square (p : ℕ) (x : Previous C p) : δ p (previousD δ p x)=0 := by
  cases p with
  | zero => simp [previousD]
  | succ p => exact hδ p x

theorem classOf_zero_iff_previous (p : ℕ) (x : cycles δ p) :
    classOf δ hδ p x=0 ↔ ∃ y : Previous C p,previousD δ p y=x.val := by
  cases p with
  | zero =>
    constructor
    · intro h
      have hx : x=0 := by
        simpa only [zeroEquiv_classOf,map_zero] using congrArg (zeroEquiv δ hδ) h
      exact ⟨0,(congrArg Subtype.val hx).symm⟩
    · rintro ⟨y,hy⟩
      have hx : x=0 := Subtype.ext hy.symm
      rw [hx,map_zero]
  | succ p =>
    constructor
    · intro h
      obtain ⟨y,hy⟩ := (show x ∈ (boundary δ hδ p).range from (Submodule.Quotient.mk_eq_zero _).mp h)
      exact ⟨y,congrArg Subtype.val hy⟩
    · rintro ⟨y,hy⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,Subtype.ext hy⟩

variable {D : ℕ → Type v} [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    (ε : ∀ p,D p →ₗ[ℂ] D (p+1)) (hε : ∀ p x,ε (p+1) (ε p x)=0)
    (f : ∀ p,C p →ₗ[ℂ] D p) (hf : ∀ p x,f (p+1) (δ p x)=ε p (f p x))

abbrev Space (p : ℕ) := C p × Previous D p

def d (p : ℕ) : Space (C := C) (D := D) p →ₗ[ℂ] Space (C := C) (D := D) (p+1) :=
  ((δ p).comp (LinearMap.fst ℂ _ _)).prod
    ((f p).comp (LinearMap.fst ℂ _ _)-(previousD ε p).comp (LinearMap.snd ℂ _ _))

theorem d_apply (p : ℕ) (x : Space (C := C) (D := D) p) :
    d δ ε f p x=(δ p x.1,f p x.1-previousD ε p x.2) := rfl

include hδ hε hf in
theorem d_square (p : ℕ) (x : Space (C := C) (D := D) p) :
    d δ ε f (p+1) (d δ ε f p x)=0 := by
  apply Prod.ext
  · exact hδ p x.1
  · change f (p+1) (δ p x.1)-ε p (f p x.1-previousD ε p x.2)=0
    rw [hf,map_sub,previousD_square ε hε,sub_zero,sub_self]

end ANNS.NonnegativeMappingFiber
