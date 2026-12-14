module

public import ANNS.ChapterI.IntegerCochainNonnegative
public import ANNS.ChapterI.ModuleHomologyRepresentatives

/-! # Actual representatives of the integer/nonnegative comparison -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory

namespace ANNS.IntegerCochain

universe u
variable (K : CochainComplex (ModuleCat.{u} ℂ) ℤ)

def homologyClass (p : ℕ) (a : NonnegativeCohomology.cycles (d K) p) : K.homology (p : ℤ) :=
  (K.homologyπ (p : ℤ)).hom (K.cyclesMk a.val (p+1 : ℕ)
    (by simp [Nat.cast_add]) a.property)

theorem homologyEquiv_homologyClass [Subsingleton (K.X (-1))] (p : ℕ)
    (a : NonnegativeCohomology.cycles (d K) p) :
    homologyEquiv K p (homologyClass K p a)=NonnegativeCohomology.classOf (d K) (d_square K) p a := by
  cases p with
  | zero =>
    let S := K.sc' (-1) 0 1
    have hr : S.moduleCatToCycles.range=NonnegativeCohomology.boundaries (d K) (d_square K) 0 := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x,rfl⟩
      change K.X (-1) at x
      have hx : x=0 := Subsingleton.elim _ _
      subst x
      exact map_zero _
    have hh := ModuleHomologyRepresentatives.quotientIso_cyclesMk K (-1) 0 1
      (by simp) (by simp) S (Iso.refl S) a.val a.property a rfl
    change (Submodule.quotEquivOfEq _ _ hr)
      ((ModuleHomologyRepresentatives.quotientIso K (-1) 0 1 (by simp) (by simp) S (Iso.refl S)).hom.hom
        (homologyClass K 0 a))=NonnegativeCohomology.classOf (d K) (d_square K) 0 a
    rw [show (ModuleHomologyRepresentatives.quotientIso K (-1) 0 1 (by simp) (by simp) S (Iso.refl S)).hom.hom
      (homologyClass K 0 a)=Submodule.Quotient.mk a from hh]
    rfl
  | succ p =>
    let S := K.sc' (p : ℤ) (p+1 : ℕ) (p+1+1 : ℕ)
    exact ModuleHomologyRepresentatives.quotientIso_cyclesMk K (p : ℤ) (p+1 : ℕ) (p+1+1 : ℕ)
      (by simp) (by simp [Nat.cast_add]) S (Iso.refl S) a.val a.property a rfl

theorem homologyClass_surjective [Subsingleton (K.X (-1))] (p : ℕ) :
    Function.Surjective (homologyClass K p) := by
  intro x
  obtain ⟨a,ha⟩ := (NonnegativeCohomology.boundaries (d K) (d_square K) p).mkQ_surjective (homologyEquiv K p x)
  refine ⟨a,(homologyEquiv K p).injective ?_⟩
  rw [homologyEquiv_homologyClass]
  exact ha

end ANNS.IntegerCochain
