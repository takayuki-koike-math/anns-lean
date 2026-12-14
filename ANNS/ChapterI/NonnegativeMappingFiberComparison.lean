module

public import ANNS.ChapterI.NonnegativeMappingFiber

/-! # Quasi-isomorphisms and acyclic nonnegative mapping fibers

The proof uses actual cycles, boundaries and primitives. In particular it
does not omit the injectivity statement in degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

namespace ANNS.NonnegativeMappingFiber
open ANNS.NonnegativeCohomology Function
universe u v

variable {C : ℕ → Type u} [∀ p,AddCommGroup (C p)] [∀ p,Module ℂ (C p)]
    {D : ℕ → Type v} [∀ p,AddCommGroup (D p)] [∀ p,Module ℂ (D p)]
    (δ : ∀ p,C p →ₗ[ℂ] C (p+1)) (hδ : ∀ p x,δ (p+1) (δ p x)=0)
    (ε : ∀ p,D p →ₗ[ℂ] D (p+1)) (hε : ∀ p x,ε (p+1) (ε p x)=0)
    (f : ∀ p,C p →ₗ[ℂ] D p) (hf : ∀ p x,f (p+1) (δ p x)=ε p (f p x))

theorem acyclic_of_bijective (H : ∀ p,Bijective (cohomologyMap δ hδ ε hε f hf p)) (p : ℕ) :
    Subsingleton (Cohomology (d δ ε f) (d_square δ hδ ε hε f hf) p) := by
  cases p with
  | zero =>
    have hz : ∀ x : cycles (d δ ε f) 0,x=0 := by
      intro x
      have hdx : δ 0 x.val.1=0 := congrArg Prod.fst x.property
      have hfx : f 0 x.val.1=0 := by
        have h : f 0 x.val.1-previousD ε 0 x.val.2=0 := congrArg Prod.snd x.property
        simpa only [previousD,LinearMap.zero_apply,sub_zero] using h
      let a : cycles δ 0 := ⟨x.val.1,hdx⟩
      have hfa : cyclesMap δ ε f hf 0 a=0 := Subtype.ext hfx
      have ha : classOf δ hδ 0 a=0 := (H 0).1 (by
        rw [cohomologyMap_classOf,hfa,map_zero,map_zero])
      obtain ⟨y,hy⟩ := (classOf_zero_iff_previous δ hδ 0 a).mp ha
      apply Subtype.ext
      apply Prod.ext
      · exact hy.symm
      · exact Subsingleton.elim _ _
    let : Subsingleton (cycles (d δ ε f) 0) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact (zeroEquiv (d δ ε f) (d_square δ hδ ε hε f hf)).injective.subsingleton
  | succ p =>
    apply subsingleton_of_primitives
    intro x hx
    have hdx : δ (p+1) x.1=0 := congrArg Prod.fst hx
    have hfx : f (p+1) x.1=ε p x.2 := sub_eq_zero.mp (congrArg Prod.snd hx)
    let a : cycles δ (p+1) := ⟨x.1,hdx⟩
    have hfa : classOf ε hε (p+1) (cyclesMap δ ε f hf (p+1) a)=0 :=
      (classOf_zero_iff_previous ε hε (p+1) _).mpr ⟨x.2,hfx.symm⟩
    have ha : classOf δ hδ (p+1) a=0 := (H (p+1)).1 (hfa.trans (map_zero _).symm)
    obtain ⟨u,hu⟩ := (classOf_zero_iff_previous δ hδ (p+1) a).mp ha
    change δ p u=x.1 at hu
    let z : cycles ε p := ⟨x.2-f p u,by
      change ε p (x.2-f p u)=0
      rw [map_sub,← hf,hu,← hfx,sub_self]⟩
    obtain ⟨v,hv⟩ := (H p).2 (classOf ε hε p z)
    obtain ⟨b,rfl⟩ := (boundaries δ hδ p).mkQ_surjective v
    have hb : classOf ε hε p (cyclesMap δ ε f hf p b-z)=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hv
    obtain ⟨w,hw⟩ := (classOf_zero_iff_previous ε hε p _).mp hb
    refine ⟨(u+b.val,w),?_⟩
    apply Prod.ext
    · change δ p (u+b.val)=x.1
      rw [map_add,b.property,add_zero,hu]
    · change f p (u+b.val)-previousD ε p w=x.2
      change previousD ε p w=f p b.val-(x.2-f p u) at hw
      rw [map_add,hw]
      abel

theorem bijective_of_acyclic
    (H : ∀ p,Subsingleton (Cohomology (d δ ε f) (d_square δ hδ ε hε f hf) p))
    (p : ℕ) : Bijective (cohomologyMap δ hδ ε hε f hf p) := by
  have hzero : ∀ z : Cohomology δ hδ p,cohomologyMap δ hδ ε hε f hf p z=0 → z=0 := by
    intro z hz
    obtain ⟨x,rfl⟩ := (boundaries δ hδ p).mkQ_surjective z
    obtain ⟨y,hy⟩ := (classOf_zero_iff_previous ε hε p (cyclesMap δ ε f hf p x)).mp hz
    let a : cycles (d δ ε f) p := ⟨(x.val,y),by
      apply Prod.ext
      · exact x.property
      · exact sub_eq_zero.mpr hy.symm⟩
    let := H p
    have ha : classOf (d δ ε f) (d_square δ hδ ε hε f hf) p a=0 := Subsingleton.elim _ _
    obtain ⟨b,hb⟩ := (classOf_zero_iff_previous (d δ ε f) (d_square δ hδ ε hε f hf) p a).mp ha
    apply (classOf_zero_iff_previous δ hδ p x).mpr
    cases p with
    | zero => exact ⟨0,congrArg Prod.fst hb⟩
    | succ p => exact ⟨b.1,congrArg Prod.fst hb⟩
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero (x-y)
    rw [map_sub,hxy,sub_self]
  · intro z
    obtain ⟨y,rfl⟩ := (boundaries ε hε p).mkQ_surjective z
    let a : Space (C := C) (D := D) (p+1) := (0,y.val)
    have ha : d δ ε f (p+1) a=0 := by
      apply Prod.ext
      · exact map_zero (δ (p+1))
      · change f (p+1) 0-ε p y.val=0
        rw [map_zero,y.property,sub_zero]
    let := H (p+1)
    obtain ⟨b,hb⟩ := primitive_of_subsingleton (d δ ε f) (d_square δ hδ ε hε f hf) p a ha
    let x : cycles δ p := ⟨b.1,congrArg Prod.fst hb⟩
    refine ⟨classOf δ hδ p x,?_⟩
    rw [cohomologyMap_classOf]
    apply sub_eq_zero.mp
    change classOf ε hε p (cyclesMap δ ε f hf p x)-classOf ε hε p y=0
    rw [← map_sub]
    apply (classOf_zero_iff_previous ε hε p _).mpr
    refine ⟨b.2,?_⟩
    have h := congrArg Prod.snd hb
    change f p b.1-previousD ε p b.2=y.val at h
    change previousD ε p b.2=f p b.1-y.val
    rw [← h]
    abel

end ANNS.NonnegativeMappingFiber
