module

public import ANNS.Foundations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Kernel/image cohomology and inclusions of graded subcomplexes

This algebraic interface lets the diagonal elimination argument descend
to actual quotients. Surjectivity uses representatives modulo boundaries;
injectivity uses an actual primitive in the smaller subcomplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.Integral

variable {V : Type*} [AddCommGroup V] (d : V →ₗ[ℤ] V)

structure GradedSubcomplex where
  space : ℤ → Submodule ℤ V
  stable : ∀ m {x : V},x ∈ space m → d x ∈ space (m+1)

namespace GradedSubcomplex
variable {d} (S : GradedSubcomplex d) (hd : ∀ x,d (d x)=0)

def cycles (m : ℤ) : Submodule ℤ V := S.space m ⊓ d.ker

instance (m : ℤ) : AddCommGroup (S.cycles m) := (S.cycles m).addCommGroup
instance (m : ℤ) : Module ℤ (S.cycles m) := (S.cycles m).module

def boundary (m : ℤ) : S.space (m-1) →ₗ[ℤ] S.cycles m :=
  (d.comp (S.space (m-1)).subtype).codRestrict _ (fun x ↦ by
    constructor
    · change d x.val ∈ S.space m
      have H := S.stable (m-1) x.property
      simpa only [sub_add_cancel] using H
    · exact hd x.val)

abbrev Cohomology (m : ℤ) := S.cycles m ⧸ (S.boundary hd m).range

def classOf (m : ℤ) : S.cycles m →ₗ[ℤ] S.Cohomology hd m := (S.boundary hd m).range.mkQ

theorem classOf_surjective (m : ℤ) : Surjective (S.classOf hd m) :=
  (S.boundary hd m).range.mkQ_surjective

theorem classOf_zero_iff (m : ℤ) (x : S.cycles m) : S.classOf hd m x=0 ↔
    ∃ u : S.space (m-1),d u.val=x.val := by
  change (Submodule.Quotient.mk x : S.Cohomology hd m)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,congrArg Subtype.val hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,Subtype.ext hu⟩

variable (T : GradedSubcomplex d) (hST : ∀ m,S.space m ≤ T.space m)

def inclusionCycles (m : ℤ) : S.cycles m →ₗ[ℤ] T.cycles m :=
  (S.cycles m).subtype.codRestrict _ (fun x ↦ ⟨hST m x.property.1,x.property.2⟩)

def inclusion (m : ℤ) : S.Cohomology hd m →ₗ[ℤ] T.Cohomology hd m :=
  (S.boundary hd m).range.mapQ (T.boundary hd m).range (S.inclusionCycles T hST m) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨u.val,hST (m-1) u.property⟩,rfl⟩)

theorem inclusion_classOf (m : ℤ) (x : S.cycles m) :
    S.inclusion hd T hST m (S.classOf hd m x)=T.classOf hd m (S.inclusionCycles T hST m x) := rfl

theorem inclusion_surjective (m : ℤ)
    (hrep : ∀ x : T.cycles m,∃ y : S.cycles m,∃ t : T.space (m-1),y.val-x.val=d t.val) :
    Surjective (S.inclusion hd T hST m) := by
  intro z
  obtain ⟨x,rfl⟩ := T.classOf_surjective hd m z
  obtain ⟨y,t,ht⟩ := hrep x
  refine ⟨S.classOf hd m y,?_⟩
  rw [S.inclusion_classOf]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨t,Subtype.ext ht.symm⟩

theorem inclusion_injective (m : ℤ)
    (hprim : ∀ x : S.cycles m,(∃ t : T.space (m-1),d t.val=x.val) →
      ∃ u : S.space (m-1),d u.val=x.val) :
    Injective (S.inclusion hd T hST m) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨x,rfl⟩ := S.classOf_surjective hd m z
  change S.classOf hd m x=0
  apply (S.classOf_zero_iff hd m x).mpr
  apply hprim x
  exact (T.classOf_zero_iff hd m (S.inclusionCycles T hST m x)).mp hz

def inclusionEquiv (m : ℤ)
    (hrep : ∀ x : T.cycles m,∃ y : S.cycles m,∃ t : T.space (m-1),y.val-x.val=d t.val)
    (hprim : ∀ x : S.cycles m,(∃ t : T.space (m-1),d t.val=x.val) →
      ∃ u : S.space (m-1),d u.val=x.val) :
    S.Cohomology hd m ≃ₗ[ℤ] T.Cohomology hd m :=
  LinearEquiv.ofBijective (S.inclusion hd T hST m)
    ⟨S.inclusion_injective hd T hST m hprim,S.inclusion_surjective hd T hST m hrep⟩

end GradedSubcomplex
end ANNS.Integral
