module

public import ANNS.ChapterI.GradedSubcomplex

/-! # Actual cochain equivalences descend to graded kernel/image quotients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.GradedSubcomplex

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d : V →ₗ[ℂ] V} {e : W →ₗ[ℂ] W} (S : GradedSubcomplex d) (T : GradedSubcomplex e)
    (f : V ≃ₗ[ℂ] W) (hf : ∀ x,e (f x)=f (d x))
    (hs : ∀ m x,x ∈ S.space m ↔ f x ∈ T.space m)

def cyclesEquiv (m : ℤ) : S.cycles m ≃ₗ[ℂ] T.cycles m where
  toFun x := ⟨f x.val,⟨(hs m x.val).mp x.property.1,by
    change e (f x.val)=0
    rw [hf,x.property.2,map_zero]⟩⟩
  invFun y := ⟨f.symm y.val,⟨(hs m (f.symm y.val)).mpr (by rw [LinearEquiv.apply_symm_apply]; exact y.property.1),by
    change d (f.symm y.val)=0
    apply f.injective
    rw [map_zero,← hf,LinearEquiv.apply_symm_apply]
    exact y.property.2⟩⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (f.map_add _ _)
  map_smul' z x := Subtype.ext (f.map_smul _ _)

variable (hd : ∀ x,d (d x)=0) (he : ∀ y,e (e y)=0)

theorem cyclesEquiv_boundaries (m : ℤ) :
    (S.boundary hd m).range.map (S.cyclesEquiv T f hf hs m).toLinearMap=(T.boundary he m).range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,rfl⟩ := hx
    exact ⟨⟨f u.val,(hs (m-1) u.val).mp u.property⟩,Subtype.ext (hf u.val)⟩
  · rintro _ ⟨y,rfl⟩
    let u : S.space (m-1) := ⟨f.symm y.val,(hs (m-1) (f.symm y.val)).mpr (by rw [LinearEquiv.apply_symm_apply]; exact y.property)⟩
    refine ⟨S.boundary hd m u,⟨u,rfl⟩,?_⟩
    apply Subtype.ext
    change f (d (f.symm y.val))=e y.val
    rw [← hf,LinearEquiv.apply_symm_apply]

def cohomologyEquiv (m : ℤ) : S.Cohomology hd m ≃ₗ[ℂ] T.Cohomology he m :=
  Submodule.Quotient.equiv _ _ (S.cyclesEquiv T f hf hs m)
    (S.cyclesEquiv_boundaries T f hf hs hd he m)

theorem cohomologyEquiv_classOf (m : ℤ) (x : S.cycles m) :
    S.cohomologyEquiv T f hf hs hd he m (S.classOf hd m x)=
      T.classOf he m (S.cyclesEquiv T f hf hs m x) := rfl

end ANNS.GradedSubcomplex
