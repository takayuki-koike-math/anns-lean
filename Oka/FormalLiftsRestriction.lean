module

public import Oka.OpenDirect

/-! Restriction of the morphism of resolutions and functoriality of the restricted homology comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Open Locality HomologicalComplex InjectiveResolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} R} {K L : SheafOfModules.{0} S}
variable (w : M ⟶ N) (q : ℕ) (U : Opens Y) (P : Opens X)
variable (T : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S) [T.Additive]
variable (W : SheafOfModules.{0} (ring P R) ⥤ SheafOfModules.{0} (ring U S)) [W.Additive]

theorem resolution_comm (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : I.cocomplex ⟶ J.cocomplex) (e : I.ι.f 0 ≫ φ.f 0 = w ≫ J.ι.f 0) :
    (resolution P I).ι.f 0 ≫ (((resF P R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ).f 0 =
      (resF P R).map w ≫ (resolution P J).ι.f 0 := by
  change (𝟙 _ ≫ (resF P R).map (I.ι.f 0)) ≫ (resF P R).map (φ.f 0) =
    _ ≫ 𝟙 _ ≫ (resF P R).map (J.ι.f 0)
  rw [Category.id_comp,Category.id_comp,← Functor.map_comp,e,Functor.map_comp]

theorem restrict_homology {I J : CochainComplex (SheafOfModules.{0} S) ℕ} (φ : I ⟶ J) :
    let _ := preserves U S
    (resF U S).map (homologyMap φ q) ≫ ((J.sc q).mapHomologyIso (resF U S)).inv =
      ((I.sc q).mapHomologyIso (resF U S)).inv ≫
        homologyMap (((resF U S).mapHomologicalComplex (ComplexShape.up ℕ)).map φ) q := by
  let _ := preserves U S
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ (ComplexShape.up ℕ) q).map φ) (resF U S)

theorem restrict_derived (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : I.cocomplex ⟶ J.cocomplex) (e : I.ι.f 0 ≫ φ.f 0 = w ≫ J.ι.f 0) :
    (resF U S).map ((T.rightDerived q).map w) ≫
      ((resF U S).mapIso (J.isoRightDerivedObj T q)).hom =
    ((resF U S).mapIso (I.isoRightDerivedObj T q)).hom ≫
      (resF U S).map (homologyMap ((T.mapHomologicalComplex _).map φ) q) := by
  rw [Functor.mapIso_hom,Functor.mapIso_hom,← Functor.map_comp,
    isoRightDerivedObj_hom_naturality _ _ _ φ e,Functor.map_comp]
  rfl
end Oka.Grauert.FormalLifts
