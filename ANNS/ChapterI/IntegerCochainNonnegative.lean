module

public import ANNS.ChapterI.NonnegativeCohomologyHomology

/-! # Nonnegative cohomology of an actual integer cochain complex

The degree-zero comparison explicitly uses vanishing in degree -1. Higher
degrees use the same two differentials and the same kernel/image quotient.
-/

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

abbrev Space (p : ℕ) := K.X (p : ℤ)

def d (p : ℕ) : Space K p →ₗ[ℂ] Space K (p+1) := (K.d p (p+1 : ℕ)).hom

theorem d_square (p : ℕ) (x : Space K p) : d K (p+1) (d K p x)=0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d p (p+1 : ℕ) (p+1+1 : ℕ))) x

def homologyEquiv [Subsingleton (K.X (-1))] (p : ℕ) :
    K.homology (p : ℤ) ≃ₗ[ℂ]
      NonnegativeCohomology.Cohomology (d K) (d_square K) p := by
  cases p with
  | zero =>
    let S := K.sc' (-1) 0 1
    have e := ((K.homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫
      ShortComplex.homologyMapIso (Iso.refl S) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv
    have hr : S.moduleCatToCycles.range=NonnegativeCohomology.boundaries (d K) (d_square K) 0 := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x,rfl⟩
      change K.X (-1) at x
      have hx : x=0 := Subsingleton.elim _ _
      subst x
      exact map_zero _
    exact e.trans (Submodule.quotEquivOfEq _ _ hr)
  | succ p =>
    let S := K.sc' (p : ℤ) (p+1 : ℕ) (p+1+1 : ℕ)
    have e := ((K.homologyIsoSc' (p : ℤ) (p+1 : ℕ) (p+1+1 : ℕ)
      (by simp) (by simp [Nat.cast_add])) ≪≫ ShortComplex.homologyMapIso (Iso.refl S) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv
    exact e

variable {K} {L : CochainComplex (ModuleCat.{u} ℂ) ℤ} (f : K ⟶ L)

def map (p : ℕ) : Space K p →ₗ[ℂ] Space L p := (f.f p).hom

theorem map_d (p : ℕ) (x : Space K p) :
    map f (p+1) (d K p x)=d L p (map f p x) :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm p (p+1 : ℕ))) x).symm

end ANNS.IntegerCochain
