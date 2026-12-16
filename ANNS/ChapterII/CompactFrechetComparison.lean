module

public import ANNS.ChapterII.CompactFrechetTopology
public import ANNS.ChapterII.TopologicalComparisonQuotient
public import ANNS.ChapterII.CechLerayComparison

/-! # II.3.118. Algebraic identification of the topological quotient

The comparison works on an arbitrary family of opens, so the family may
cover a neighborhood rather than the whole ambient space.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


variable (F : AbSheaf X) [SectionSpaces F] (U : ι → Opens X)

def classes (n : ℕ) : Zc F U n →+ Hc F U n :=
  AddMonoidHom.mk' (fun a : Zc F U n ↦ cl a.val (show d F U n a.val = 0 from a.property))
    (fun a b ↦ cl_add a.val b.val a.property b.property)

theorem zero_iff (n : ℕ) (a : Zc F U n) : classes F U n a = 0 ↔ a ∈ Bc F U n := by
  cases n with
  | zero =>
    change classes F U 0 a = 0 ↔ a = 0
    constructor
    · intro hz
      exact Subtype.ext (TopologicalComparison.zeroClass (K := OrderedCech.complex F.obj U)
        a.val (by
          have h : coboundary F.obj U 0 a.val = 0 := a.property
          rw [coboundary_eq] at h
          exact h) hz)
    · rintro rfl
      exact map_zero _
  | succ n =>
    change cl a.val (show d F U (n+1) a.val = 0 from a.property) = 0 ↔ _
    rw [cl_zero_iff]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,Subtype.ext hb⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,rfl⟩

def onClasses (n : ℕ) : Q F U n →+ Hc F U n :=
  QuotientAddGroup.lift (Bc F U n).toAddSubgroup (classes F U n)
    (fun a ha ↦ (zero_iff F U n a).mpr ha)

def cechEquiv (n : ℕ) : Q F U n ≃+ Hc F U n :=
  AddEquiv.ofBijective (onClasses F U n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z
      obtain ⟨a,rfl⟩ := (Bc F U n).mkQ_surjective z
      exact fun hz ↦ (Submodule.Quotient.mk_eq_zero _).mpr ((zero_iff F U n a).mp hz)
    · intro z
      obtain ⟨b,hb,rfl⟩ := cl_surj z
      exact ⟨Submodule.Quotient.mk (show Zc F U n from ⟨b,hb⟩),rfl⟩)

def lerayEquiv (h : Leray F U) (n : ℕ) : Q F U n ≃+ Hs F n :=
  (cechEquiv F U n).trans (AddEquiv.ofBijective (kappa F n h.1) (leray_bijective h n))

variable {U : ι → Opens X} {V : κ → Opens X}

theorem cechEquiv_pull (r : Refinement U V) (n : ℕ) (a : Q F U n) :
    cechEquiv F V n (pullQ F r n a) = onH F.obj r n (cechEquiv F U n a) := by
  obtain ⟨b,rfl⟩ := (Bc F U n).mkQ_surjective a
  exact (cl_pull r b.val (show d F U n b.val = 0 from b.property)).symm

theorem pullQ_independent (r s : Refinement U V) (n : ℕ) : pullQ F r n = pullQ F s n := by
  apply ContinuousLinearMap.ext
  intro a
  apply (cechEquiv F V n).injective
  rw [cechEquiv_pull,cechEquiv_pull,independent F.obj r s n]

theorem pullQ_comp {τ : Type u} {D : τ → Opens X} (r : Refinement U V)
    (s : Refinement V D) (n : ℕ) :
    (pullQ F s n).comp (pullQ F r n) = pullQ F (r.comp s) n := by
  apply ContinuousLinearMap.ext
  intro a
  apply (cechEquiv F D n).injective
  rw [ContinuousLinearMap.comp_apply,cechEquiv_pull,cechEquiv_pull,cechEquiv_pull,
    onH_comp,ConcreteCategory.comp_apply]

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
