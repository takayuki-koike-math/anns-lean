module

public import ANNS.ChapterI.IntegralGradedSubcomplexMap

/-! # Degreewise bijective actual cochain maps induce cohomology bijections -/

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

def spaceMap (m : ℤ) : S.space m →ₗ[ℤ] T.space m :=
  (f.comp (S.space m).subtype).codRestrict _ (fun x ↦ hs m x.val x.property)

variable (hd : ∀ x,d (d x)=0) (he : ∀ y,e (e y)=0)
    (hbij : ∀ m,Bijective (S.spaceMap T f hs m))

include hbij in
theorem cohomologyMap_bijective (m : ℤ) : Bijective (S.cohomologyMap T f hf hs hd he m) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x,rfl⟩ := S.classOf_surjective hd m z
    change S.classOf hd m x=0
    apply (S.classOf_zero_iff hd m x).mpr
    obtain ⟨b,hb⟩ := (T.classOf_zero_iff he m (S.cyclesMap T f hf hs m x)).mp hz
    obtain ⟨a,ha⟩ := (hbij (m-1)).2 b
    refine ⟨a,?_⟩
    have hfa : f a.val=b.val := congrArg Subtype.val ha
    have heq : S.spaceMap T f hs m ⟨(S.boundary hd m a).val,(S.boundary hd m a).property.1⟩=
        S.spaceMap T f hs m ⟨x.val,x.property.1⟩ := by
      apply Subtype.ext
      change f (d a.val)=f x.val
      rw [← hf,hfa]
      exact hb
    exact congrArg Subtype.val ((hbij m).1 heq)
  · intro z
    obtain ⟨x,rfl⟩ := T.classOf_surjective he m z
    obtain ⟨a,ha⟩ := (hbij m).2 ⟨x.val,x.property.1⟩
    have hfa : f a.val=x.val := congrArg Subtype.val ha
    have hclosed : d a.val=0 := by
      have heq : S.spaceMap T f hs (m+1) ⟨d a.val,S.stable m a.property⟩=
          S.spaceMap T f hs (m+1) 0 := by
        apply Subtype.ext
        change f (d a.val)=f 0
        rw [← hf,hfa,map_zero]
        exact x.property.2
      exact congrArg Subtype.val ((hbij (m+1)).1 heq)
    let y : S.cycles m := ⟨a.val,a.property,hclosed⟩
    refine ⟨S.classOf hd m y,?_⟩
    rw [S.cohomologyMap_classOf]
    exact congrArg (T.classOf he m) (Subtype.ext hfa)

end ANNS.Integral.GradedSubcomplex
