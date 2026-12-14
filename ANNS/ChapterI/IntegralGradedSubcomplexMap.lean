module

public import ANNS.ChapterI.IntegralGradedSubcomplex

/-! # Functoriality of actual graded kernel/image quotients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.Integral.GradedSubcomplex

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {d : V →ₗ[ℤ] V} {e : W →ₗ[ℤ] W} (S : GradedSubcomplex d) (T : GradedSubcomplex e)
    (f : V →ₗ[ℤ] W) (hf : ∀ x,e (f x)=f (d x))
    (hs : ∀ m x,x ∈ S.space m → f x ∈ T.space m)

def cyclesMap (m : ℤ) : S.cycles m →ₗ[ℤ] T.cycles m :=
  (f.comp (S.cycles m).subtype).codRestrict _ (fun x ↦ by
    constructor
    · exact hs m x.val x.property.1
    · change e (f x.val)=0
      rw [hf,x.property.2,map_zero])

variable (hd : ∀ x,d (d x)=0) (he : ∀ y,e (e y)=0)

def cohomologyMap (m : ℤ) : S.Cohomology hd m →ₗ[ℤ] T.Cohomology he m :=
  (S.boundary hd m).range.mapQ (T.boundary he m).range (S.cyclesMap T f hf hs m) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f x.val,hs (m-1) x.val x.property⟩,Subtype.ext (hf x.val)⟩)

theorem cohomologyMap_classOf (m : ℤ) (x : S.cycles m) :
    S.cohomologyMap T f hf hs hd he m (S.classOf hd m x)=
      T.classOf he m (S.cyclesMap T f hf hs m x) := rfl

variable (S' : GradedSubcomplex d) (T' : GradedSubcomplex e)
    (hi : ∀ m,S.space m ≤ S'.space m) (hj : ∀ m,T.space m ≤ T'.space m)
    (hs' : ∀ m x,x ∈ S'.space m → f x ∈ T'.space m)

theorem cohomologyMap_inclusion (m : ℤ) (x : S.Cohomology hd m) :
    S'.cohomologyMap T' f hf hs' hd he m (S.inclusion hd S' hi m x)=
      T.inclusion he T' hj m (S.cohomologyMap T f hf hs hd he m x) := by
  obtain ⟨a,rfl⟩ := S.classOf_surjective hd m x
  rfl

end ANNS.Integral.GradedSubcomplex
