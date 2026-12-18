module

public import Oka.RestrictionFactor

/-! The restricted module represents maps into direct images. The factor through the restriction unit is unique on every open of the subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R} (w : M ⟶ push (map D E) K)

theorem hom_ext {a b : sheaf D c M E ⟶ K}
    (h : unit D c M E ≫ (direct (map D E)).map a =
      unit D c M E ≫ (direct (map D E)).map b) : a = b := by
  have e (U : Opens Y) (s : Sec M U) :
      action a _ (restrict D c E s) = action b _ (restrict D c E s) :=
    congrArg (fun f : M ⟶ push (map D E) K => action f U s) h
  have l (P : Opens E) (s : Sec (sheaf D c M E) P) :
      action a P s = action b P s := by
    apply germ_ext (inducedScalars D c E)
    intro x
    obtain ⟨Q,i,q,U,j,t,h⟩ := local_rep D c s x.property
    rw [← ComplexStalk.at_res _ i q,← ComplexStalk.at_res _ i q (action b P s),
      ← action_res,← action_res,h,action_res,action_res,e]
  ext U s
  exact l _ s

theorem universal : ∃! a : sheaf D c M E ⟶ K, unit D c M E ≫ (direct (map D E)).map a = w :=
  ⟨factor D c w,fac D c w,fun _ h => hom_ext D c (h.trans (fac D c w).symm)⟩

def homEquiv (E : Set Y) (M : SheafOfModules.{0} S) (K : SheafOfModules.{0} (B.induced E).R) :
    (sheaf D c M E ⟶ K) ≃ (M ⟶ (direct (map D E)).obj K) where
  toFun a := unit D c M E ≫ (direct (map D E)).map a
  invFun := factor D c
  left_inv _ := hom_ext D c (fac D c _)
  right_inv := fac D c
end Oka.Grauert.Restriction
