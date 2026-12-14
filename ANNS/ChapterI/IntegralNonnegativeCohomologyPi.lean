module

public import ANNS.ChapterI.IntegralNonnegativeCohomologyExactness
public import ANNS.ChapterI.IntegralNonnegativeCohomologyEquiv

/-! # Componentwise cohomology of actual products of complexes

The equivalence is induced by taking each component of an actual cycle.
The inverse chooses representatives; equality is proved using actual
componentwise boundaries. Infinite products are allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace ANNS.Integral.NonnegativeCohomology

universe u v
variable (I : Type u) {C : ℕ → Type v} [∀ p,AddCommGroup (C p)]
    (δ : ∀ p,C p →ₗ[ℤ] C (p+1)) (hδ : ∀ p x,δ (p+1) (δ p x)=0)

def piDifferential (p : ℕ) : (I → C p) →ₗ[ℤ] (I → C (p+1)) where
  toFun x i := δ p (x i)
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' z x := by funext i; exact (δ p).map_smul z (x i)

include hδ in
theorem piDifferential_square (p : ℕ) (x : I → C p) :
    piDifferential I δ (p+1) (piDifferential I δ p x)=0 := by
  funext i
  exact hδ p (x i)

def piCyclesEquiv (p : ℕ) : cycles (piDifferential I δ) p ≃ₗ[ℤ] (I → cycles δ p) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun x := ⟨fun i ↦ (x i).val,funext (fun i ↦ (x i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piCyclesClass (p : ℕ) : cycles (piDifferential I δ) p →ₗ[ℤ] (I → Cohomology δ hδ p) where
  toFun x i := classOf δ hδ p (piCyclesEquiv I δ p x i)
  map_add' x y := by
    funext i
    rw [map_add,Pi.add_apply,map_add]
    rfl
  map_smul' z x := by
    funext i
    rw [map_smul,Pi.smul_apply,map_smul]
    rfl

theorem piCyclesClass_ker (p : ℕ) :
    (piCyclesClass I δ hδ p).ker=boundaries (piDifferential I δ) (piDifferential_square I δ hδ) p := by
  ext x
  cases p with
  | zero =>
    constructor
    · intro h
      change x=0
      apply Subtype.ext
      funext i
      have hi := congrFun h i
      have he := congrArg (zeroEquiv δ hδ) hi
      change (piCyclesEquiv I δ 0 x i).val=0
      exact congrArg Subtype.val he
    · intro h
      have hx : x=0 := h
      rw [hx]
      exact map_zero _
  | succ p =>
    constructor
    · intro h
      have hs : ∀ i,∃ y : C p,δ p y=x.val i := by
        intro i
        have hi : classOf δ hδ (p+1) (piCyclesEquiv I δ (p+1) x i)=0 := congrFun h i
        obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hi
        exact ⟨y,congrArg Subtype.val hy⟩
      choose y hy using hs
      exact ⟨y,Subtype.ext (funext hy)⟩
    · rintro ⟨y,rfl⟩
      funext i
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨y i,rfl⟩

def piCohomologyMap (p : ℕ) :
    Cohomology (piDifferential I δ) (piDifferential_square I δ hδ) p →ₗ[ℤ]
      (I → Cohomology δ hδ p) :=
  (boundaries (piDifferential I δ) (piDifferential_square I δ hδ) p).liftQ
    (piCyclesClass I δ hδ p) (by rw [piCyclesClass_ker])

theorem piCohomologyMap_classOf (p : ℕ) (x : cycles (piDifferential I δ) p) (i : I) :
    piCohomologyMap I δ hδ p (classOf _ _ p x) i=
      classOf δ hδ p (piCyclesEquiv I δ p x i) := rfl

theorem piCohomologyMap_bijective (p : ℕ) : Function.Bijective (piCohomologyMap I δ hδ p) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    refine Quotient.inductionOn x ?_ hx
    intro a ha
    change classOf (piDifferential I δ) (piDifferential_square I δ hδ) p a=0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← piCyclesClass_ker]
    exact ha
  · intro x
    choose a ha using fun i ↦ (boundaries δ hδ p).mkQ_surjective (x i)
    refine ⟨classOf _ _ p ((piCyclesEquiv I δ p).symm a),?_⟩
    funext i
    rw [piCohomologyMap_classOf,LinearEquiv.apply_symm_apply]
    exact ha i

def piCohomologyEquiv (p : ℕ) :
    Cohomology (piDifferential I δ) (piDifferential_square I δ hδ) p ≃ₗ[ℤ]
      (I → Cohomology δ hδ p) :=
  LinearEquiv.ofBijective (piCohomologyMap I δ hδ p) (piCohomologyMap_bijective I δ hδ p)

theorem piCohomologyEquiv_classOf (p : ℕ) (x : cycles (piDifferential I δ) p) (i : I) :
    piCohomologyEquiv I δ hδ p (classOf _ _ p x) i=
      classOf δ hδ p (piCyclesEquiv I δ p x i) := rfl

end ANNS.Integral.NonnegativeCohomology
