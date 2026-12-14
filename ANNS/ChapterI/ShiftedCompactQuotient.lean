module

public import ANNS.ChapterI.NonnegativeCohomologyAdapter

/-! # I.8.46. Inverse degree-shifting maps on actual quotients. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.ShiftedCompactQuotient

open NonnegativeCohomology

variable {C D : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)]
    (d : ∀ n,C n →ₗ[ℂ] C (n+1)) (hd : ∀ n x,d (n+1) (d n x)=0)
    (δ : ∀ n,D n →ₗ[ℂ] D (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (F : ∀ n,D (n+1) →ₗ[ℂ] C n) (G : ∀ n,C n →ₗ[ℂ] D (n+1))
    (hF : ∀ n x,F (n+1) (δ (n+1) x)+d n (F n x)=0)
    (hG : ∀ n x,δ (n+1) (G n x)= -G (n+1) (d n x))
    (h0 : ∀ x,F 0 (δ 0 x)=0)
    (n : ℕ)

/-- Keep the quotient's instances abstract when specializing to a large dependent bundle. -/
def H := Cohomology d hd n
instance : AddCommGroup (H d hd n) := Submodule.Quotient.addCommGroup _
instance : Module ℂ (H d hd n) := Submodule.Quotient.module _
def mk : cycles d n →ₗ[ℂ] H d hd n := classOf d hd n

def lower : cycles δ (n+1) →ₗ[ℂ] cycles d n where
  toFun η := ⟨F n η.val,by
    have h := hF n η.val
    rw [show δ (n+1) η.val=0 from η.property,map_zero,zero_add] at h
    exact h⟩
  map_add' _ _ := Subtype.ext ((F n).map_add _ _)
  map_smul' _ _ := Subtype.ext ((F n).map_smul _ _)

def raise : cycles d n →ₗ[ℂ] cycles δ (n+1) where
  toFun η := ⟨G n η.val,by
    change δ (n+1) (G n η.val)=0
    rw [hG,show d n η.val=0 from η.property,map_zero,neg_zero]⟩
  map_add' _ _ := Subtype.ext ((G n).map_add _ _)
  map_smul' _ _ := Subtype.ext ((G n).map_smul _ _)

def lowerQ : Cohomology δ hδ (n+1) →ₗ[ℂ] Cohomology d hd n :=
  (boundaries δ hδ (n+1)).mapQ (boundaries d hd n) (lower d δ F hF n) (by
    rintro _ ⟨ζ,rfl⟩
    cases n with
    | zero =>
      change lower d δ F hF 0 (boundary δ hδ 0 ζ)=0
      exact Subtype.ext (h0 ζ)
    | succ n =>
      refine ⟨-F n ζ,?_⟩
      apply Subtype.ext
      change d n (-F n ζ)=F (n+1) (δ (n+1) ζ)
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (hF n ζ)).symm)

def raiseQ : Cohomology d hd n →ₗ[ℂ] Cohomology δ hδ (n+1) :=
  (boundaries d hd n).mapQ (boundaries δ hδ (n+1)) (raise d δ G hG n) (by
    intro η hη
    cases n with
    | zero =>
      rw [show η=0 from hη]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨ζ,rfl⟩ := hη
      refine ⟨-G n ζ,?_⟩
      apply Subtype.ext
      change δ (n+1) (-G n ζ)=G (n+1) (d n ζ)
      rw [map_neg,hG,neg_neg])

def equiv (hi : ∀ x,F n (G n x)=x)
    (hk : ∀ x,δ (n+1) x=0 → ∃ z,δ n z=x-G n (F n x)) :
    H δ hδ (n+1) ≃ₗ[ℂ] H d hd n :=
  { lowerQ d hd δ hδ F hF h0 n with
    invFun := raiseQ d hd δ hδ G hG n
    left_inv := by
      intro x
      obtain ⟨η,rfl⟩ := (boundaries δ hδ (n+1)).mkQ_surjective x
      symm
      change Submodule.Quotient.mk η=Submodule.Quotient.mk (p:=boundaries δ hδ (n+1))
        (raise d δ G hG n (lower d δ F hF n η))
      apply (Submodule.Quotient.eq (boundaries δ hδ (n+1))).mpr
      obtain ⟨z,hz⟩ := hk η.val η.property
      exact ⟨z,Subtype.ext hz⟩
    right_inv := by
      intro x
      obtain ⟨η,rfl⟩ := (boundaries d hd n).mkQ_surjective x
      exact congrArg (classOf d hd n) (show lower d δ F hF n (raise d δ G hG n η)=η from
        Subtype.ext (hi η.val)) }

end ANNS.ShiftedCompactQuotient
