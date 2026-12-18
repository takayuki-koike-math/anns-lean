module

public import Oka.RestrictionUniversal

/-! Pullback to a reduced subset as an actual left adjoint of direct image in the category of sheaves of modules. Its natural isomorphism class is independent of the scalar map. -/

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

variable (E)

theorem natural (M : SheafOfModules.{0} S) (K L : SheafOfModules.{0} (B.induced E).R)
    (w : K ⟶ L) (a : sheaf D c M E ⟶ K) :
    homEquiv D c E M L (a ≫ w) = homEquiv D c E M K a ≫ (direct (map D E)).map w := by
  change unit D c M E ≫ (direct (map D E)).map (a ≫ w) =
    (unit D c M E ≫ (direct (map D E)).map a) ≫ _
  rw [Functor.map_comp,Category.assoc]

def pullback : SheafOfModules.{0} S ⥤ SheafOfModules.{0} (B.induced E).R :=
  Adjunction.leftAdjointOfEquiv (G := direct (map D E)) (F_obj := fun M => sheaf D c M E)
    (homEquiv D c E) (natural D c E)

def adjunction : pullback D c E ⊣ direct (map D E) :=
  Adjunction.adjunctionOfEquivLeft (G := direct (map D E)) (F_obj := fun M => sheaf D c M E)
    (homEquiv D c E) (natural D c E)

def independent (d : ℂ →+* Coeff S ⊤) : pullback D c E ≅ pullback D d E :=
  (adjunction D c E).leftAdjointUniq (adjunction D d E)

theorem unit_eq (M : SheafOfModules.{0} S) :
    (adjunction D c E).unit.app M = unit D c M E := by
  change unit D c M E ≫ (direct (map D E)).map (𝟙 (sheaf D c M E)) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]

theorem naturality (a : M ⟶ N) :
    unit D c M E ≫ (direct (map D E)).map ((pullback D c E).map a) = a ≫ unit D c N E := by
  rw [← unit_eq,← unit_eq]
  exact ((adjunction D c E).unit.naturality a).symm
end Oka.Grauert.Restriction
