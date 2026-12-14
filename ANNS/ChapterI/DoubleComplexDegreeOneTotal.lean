module

public import ANNS.ChapterI.DoubleComplexDegreeOne

/-! # Appendix A.1: degree-one comparison via the actual total differential

The first total differentials are u ↦ (h u,v u) and
(b,c) ↦ (h b, -v b+h c, v c), exactly as in Appendix A.1.
Both edge maps are injective without positive exactness. Each is surjective
under exactness in the transverse direction. Their comparison is the same
choice-independent map constructed in `DoubleComplexDegreeOne`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.DoubleComplexDegreeOne.Diagram

variable {A B C D E F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (K : ANNS.DoubleComplexDegreeOne.Diagram A B C D E F)

def totalD0 : A →ₗ[ℂ] B × C := K.h₀.prod K.v₀

def totalD1 : (B × C) →ₗ[ℂ] D × E × F :=
  (K.h₁.comp (LinearMap.fst ℂ B C)).prod
    (((-K.vB).comp (LinearMap.fst ℂ B C)+K.hC.comp (LinearMap.snd ℂ B C)).prod
      (K.v₁.comp (LinearMap.snd ℂ B C)))

theorem total_square : K.totalD1.comp K.totalD0=0 := by
  apply LinearMap.ext
  intro u
  change (K.h₁ (K.h₀ u),(-K.vB (K.h₀ u)+K.hC (K.v₀ u),K.v₁ (K.v₀ u)))=(0,0,0)
  rw [K.h_square_apply,K.v_square_apply,K.commute_apply,neg_add_cancel]

abbrev totalCycles := K.totalD1.ker
local instance : AddCommGroup K.totalCycles := K.totalCycles.addCommGroup
local instance : Module ℂ K.totalCycles := K.totalCycles.module
local instance : AddCommGroup K.bottomCycles := K.bottomCycles.addCommGroup
local instance : Module ℂ K.bottomCycles := K.bottomCycles.module
local instance : AddCommGroup K.topCycles := K.topCycles.addCommGroup
local instance : Module ℂ K.topCycles := K.topCycles.module

def totalBoundary : A →ₗ[ℂ] K.totalCycles :=
  K.totalD0.codRestrict _ (fun u ↦ LinearMap.congr_fun K.total_square u)

abbrev TotalH1 := K.totalCycles ⧸ K.totalBoundary.range

theorem totalCycles_components (t : K.totalCycles) :
    K.h₁ t.val.1=0 ∧ K.vB t.val.1=K.hC t.val.2 ∧ K.v₁ t.val.2=0 := by
  have h : (K.h₁ t.val.1,(-K.vB t.val.1+K.hC t.val.2,K.v₁ t.val.2))=(0,0,0) := t.property
  exact ⟨congrArg Prod.fst h,neg_add_eq_zero.mp (congrArg (fun x ↦ x.2.1) h),
    congrArg (fun x ↦ x.2.2) h⟩

def bottomToTotalCycles : K.bottomCycles →ₗ[ℂ] K.totalCycles :=
  (K.bottomCycles.subtype.prod 0).codRestrict _ (fun b ↦ by
    change (K.h₁ b.val,(-K.vB b.val+K.hC 0,K.v₁ 0))=(0,0,0)
    rw [b.property.1,b.property.2,map_zero,map_zero,neg_zero,add_zero])

def topToTotalCycles : K.topCycles →ₗ[ℂ] K.totalCycles :=
  ((0 : K.topCycles →ₗ[ℂ] B).prod K.topCycles.subtype).codRestrict _ (fun c ↦ by
    change (K.h₁ 0,(-K.vB 0+K.hC c.val,K.v₁ c.val))=(0,0,0)
    rw [c.property.1,c.property.2,map_zero,map_zero,neg_zero,add_zero])

def bottomToTotal : K.BottomH1 →ₗ[ℂ] K.TotalH1 :=
  K.bottomBoundary.range.mapQ K.totalBoundary.range K.bottomToTotalCycles (by
    rintro _ ⟨u,rfl⟩
    refine ⟨u.val,?_⟩
    apply Subtype.ext
    change (K.h₀ u.val,K.v₀ u.val)=(K.h₀ u.val,0)
    rw [u.property])

def topToTotal : K.TopH1 →ₗ[ℂ] K.TotalH1 :=
  K.topBoundary.range.mapQ K.totalBoundary.range K.topToTotalCycles (by
    rintro _ ⟨u,rfl⟩
    refine ⟨u.val,?_⟩
    apply Subtype.ext
    change (K.h₀ u.val,K.v₀ u.val)=(0,K.v₀ u.val)
    rw [u.property])

theorem bottomToTotal_injective : Injective K.bottomToTotal := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨b,rfl⟩ := K.bottomBoundary.range.mkQ_surjective q
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  have hh : (K.h₀ u,K.v₀ u)=(b.val,0) := congrArg Subtype.val hu
  change (Submodule.Quotient.mk b : K.BottomH1)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨u,congrArg Prod.snd hh⟩,Subtype.ext (congrArg Prod.fst hh)⟩

theorem topToTotal_injective : Injective K.topToTotal := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨c,rfl⟩ := K.topBoundary.range.mkQ_surjective q
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  have hh : (K.h₀ u,K.v₀ u)=(0,c.val) := congrArg Subtype.val hu
  change (Submodule.Quotient.mk c : K.TopH1)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨u,congrArg Prod.fst hh⟩,Subtype.ext (congrArg Prod.snd hh)⟩

theorem bottomToTotal_surjective (hV : K.v₀.range=K.v₁.ker) : Surjective K.bottomToTotal := by
  intro q
  obtain ⟨t,rfl⟩ := K.totalBoundary.range.mkQ_surjective q
  obtain ⟨ht₁,ht₂,ht₃⟩ := K.totalCycles_components t
  have ht : t.val.2 ∈ K.v₀.range := by rw [hV]; exact ht₃
  obtain ⟨u,hu⟩ := ht
  have hb : t.val.1-K.h₀ u ∈ K.bottomCycles := by
    constructor
    · change K.h₁ (t.val.1-K.h₀ u)=0
      rw [map_sub,ht₁,K.h_square_apply,sub_self]
    · change K.vB (t.val.1-K.h₀ u)=0
      rw [map_sub,K.commute_apply,hu,ht₂,sub_self]
  let b : K.bottomCycles := ⟨t.val.1-K.h₀ u,hb⟩
  refine ⟨Submodule.Quotient.mk b,(Submodule.Quotient.eq _).mpr ?_⟩
  refine ⟨-u,?_⟩
  apply Subtype.ext
  change (K.h₀ (-u),K.v₀ (-u))=(t.val.1-K.h₀ u,0)-t.val
  apply Prod.ext
  · change K.h₀ (-u)=t.val.1-K.h₀ u-t.val.1
    rw [map_neg]
    abel
  · change K.v₀ (-u)=0-t.val.2
    rw [map_neg,hu,zero_sub]

theorem topToTotal_surjective (hH : K.h₀.range=K.h₁.ker) : Surjective K.topToTotal := by
  intro q
  obtain ⟨t,rfl⟩ := K.totalBoundary.range.mkQ_surjective q
  obtain ⟨ht₁,ht₂,ht₃⟩ := K.totalCycles_components t
  have ht : t.val.1 ∈ K.h₀.range := by rw [hH]; exact ht₁
  obtain ⟨u,hu⟩ := ht
  have hc : t.val.2-K.v₀ u ∈ K.topCycles := by
    constructor
    · change K.v₁ (t.val.2-K.v₀ u)=0
      rw [map_sub,ht₃,K.v_square_apply,sub_self]
    · change K.hC (t.val.2-K.v₀ u)=0
      rw [map_sub,← K.commute_apply,hu,ht₂,sub_self]
  let c : K.topCycles := ⟨t.val.2-K.v₀ u,hc⟩
  refine ⟨Submodule.Quotient.mk c,(Submodule.Quotient.eq _).mpr ?_⟩
  refine ⟨-u,?_⟩
  apply Subtype.ext
  change (K.h₀ (-u),K.v₀ (-u))=(0,t.val.2-K.v₀ u)-t.val
  apply Prod.ext
  · change K.h₀ (-u)=0-t.val.1
    rw [map_neg,hu,zero_sub]
  · change K.v₀ (-u)=t.val.2-K.v₀ u-t.val.2
    rw [map_neg]
    abel

def bottomTotalEquiv (hV : K.v₀.range=K.v₁.ker) : K.BottomH1 ≃ₗ[ℂ] K.TotalH1 :=
  LinearEquiv.ofBijective K.bottomToTotal ⟨K.bottomToTotal_injective,K.bottomToTotal_surjective hV⟩

def topTotalEquiv (hH : K.h₀.range=K.h₁.ker) : K.TopH1 ≃ₗ[ℂ] K.TotalH1 :=
  LinearEquiv.ofBijective K.topToTotal ⟨K.topToTotal_injective,K.topToTotal_surjective hH⟩

theorem comparison_total (hH : K.h₀.range=K.h₁.ker) (q : K.BottomH1) :
    K.topToTotal (K.comparison hH q)=K.bottomToTotal q := by
  obtain ⟨b,rfl⟩ := K.bottomBoundary.range.mkQ_surjective q
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-K.liftBottom hH b,?_⟩
  apply Subtype.ext
  change (K.h₀ (-K.liftBottom hH b),K.v₀ (-K.liftBottom hH b))=
    (0,-K.v₀ (K.liftBottom hH b))-(b.val,0)
  apply Prod.ext
  · change K.h₀ (-K.liftBottom hH b)=0-b.val
    rw [map_neg,K.liftBottom_apply,zero_sub]
  · change K.v₀ (-K.liftBottom hH b)= -K.v₀ (K.liftBottom hH b)-0
    rw [map_neg,sub_zero]

theorem comparisonEquiv_eq_total (hH : K.h₀.range=K.h₁.ker) (hV : K.v₀.range=K.v₁.ker) :
    K.comparisonEquiv hH hV=(K.bottomTotalEquiv hV).trans (K.topTotalEquiv hH).symm := by
  apply LinearEquiv.ext
  intro q
  apply (K.topTotalEquiv hH).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact K.comparison_total hH q

end ANNS.DoubleComplexDegreeOne.Diagram
