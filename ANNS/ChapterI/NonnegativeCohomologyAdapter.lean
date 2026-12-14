module

public import ANNS.ChapterI.GradedSubcomplex

/-! # A nonnegative cochain quotient and its graded realization

The zero-degree boundary is genuinely zero. A family of actual linear
equivalences commuting with the differentials induces the quotient
equivalence; its degree-zero endpoint uses vanishing of degree -1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.NonnegativeCohomology

variable {C : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)

def cycles (n : ℕ) : Submodule ℂ (C n) := (δ n).ker
instance (n : ℕ) : AddCommGroup (cycles δ n) := (cycles δ n).addCommGroup
instance (n : ℕ) : Module ℂ (cycles δ n) := (cycles δ n).module

def boundary (n : ℕ) : C n →ₗ[ℂ] cycles δ (n+1) := (δ n).codRestrict _ (hδ n)

def boundaries : (n : ℕ) → Submodule ℂ (cycles δ n)
  | 0 => ⊥
  | n+1 => (boundary δ hδ n).range

abbrev Cohomology (n : ℕ) := cycles δ n ⧸ boundaries δ hδ n

def classOf (n : ℕ) : cycles δ n →ₗ[ℂ] Cohomology δ hδ n := (boundaries δ hδ n).mkQ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d : V →ₗ[ℂ] V}
    (S : GradedSubcomplex d) (hd : ∀ x,d (d x)=0)
    (e : ∀ n,C n ≃ₗ[ℂ] S.space n)
    (he : ∀ n x,d (e n x).val=(e (n+1) (δ n x)).val)

def gradedCyclesEquiv (n : ℕ) : cycles δ n ≃ₗ[ℂ] S.cycles n where
  toFun x := ⟨(e n x.val).val,(e n x.val).property,by
    change d (e n x.val).val=0
    rw [he,x.property,map_zero]
    rfl⟩
  invFun x := ⟨(e n).symm ⟨x.val,x.property.1⟩,by
    change δ n ((e n).symm ⟨x.val,x.property.1⟩)=0
    apply (e (n+1)).injective
    apply Subtype.ext
    rw [← he,LinearEquiv.apply_symm_apply,map_zero]
    exact x.property.2⟩
  left_inv x := Subtype.ext ((e n).symm_apply_apply x.val)
  right_inv x := Subtype.ext (congrArg (fun z : S.space n ↦ z.val) ((e n).apply_symm_apply ⟨x.val,x.property.1⟩))
  map_add' x y := Subtype.ext (congrArg (fun z : S.space n ↦ z.val) ((e n).map_add x.val y.val))
  map_smul' z x := Subtype.ext (congrArg (fun z : S.space n ↦ z.val) ((e n).map_smul z x.val))

variable (hneg : S.space (-1)=⊥)

include hneg in
theorem gradedCyclesEquiv_boundaries (n : ℕ) :
    (boundaries δ hδ n).map (gradedCyclesEquiv δ S e he n).toLinearMap=(S.boundary hd n).range := by
  cases n with
  | zero =>
    rw [show boundaries δ hδ 0=⊥ from rfl,Submodule.map_bot]
    apply le_antisymm bot_le
    rintro _ ⟨u,rfl⟩
    change S.boundary hd 0 u=0
    apply Subtype.ext
    change d u.val=0
    have hu : u.val=0 := by
      have H : u.val ∈ S.space (-1) := u.property
      rwa [hneg] at H
    rw [hu,map_zero]
  | succ n =>
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨u,rfl⟩ := hx
      let b : S.space (((n+1 : ℕ) : ℤ)-1) := ⟨(e n u).val,by
        simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using (e n u).property⟩
      exact ⟨b,Subtype.ext (he n u)⟩
    · rintro _ ⟨b,rfl⟩
      let b₀ : S.space (n : ℤ) := ⟨b.val,by
        simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using b.property⟩
      let u := (e n).symm b₀
      refine ⟨boundary δ hδ n u,⟨u,rfl⟩,?_⟩
      apply Subtype.ext
      change (e (n+1) (δ n u)).val=d b.val
      rw [← he]
      exact congrArg d (congrArg Subtype.val ((e n).apply_symm_apply b₀))

def gradedCohomologyEquiv (n : ℕ) : Cohomology δ hδ n ≃ₗ[ℂ] S.Cohomology hd n :=
  Submodule.Quotient.equiv _ _ (gradedCyclesEquiv δ S e he n)
    (gradedCyclesEquiv_boundaries δ hδ S hd e he hneg n)

theorem gradedCohomologyEquiv_classOf (n : ℕ) (x : cycles δ n) :
    gradedCohomologyEquiv δ hδ S hd e he hneg n (classOf δ hδ n x)=
      S.classOf hd n (gradedCyclesEquiv δ S e he n x) := rfl

end ANNS.NonnegativeCohomology
