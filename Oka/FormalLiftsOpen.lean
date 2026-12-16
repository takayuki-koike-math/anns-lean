module

public import Oka.FormalLiftsRestriction

/-! Naturality of open base change for arbitrary additive functors commuting with restriction and then for a ringed map. -/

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

theorem compose {C : Type*} [Category* C] {A B D E F G : C}
    {l : A ⟶ B} {m : D ⟶ E} {r : F ⟶ G}
    {s : A ⟶ D} {t : B ⟶ E} {v : D ⟶ F} {z : E ⟶ G}
    (h : l ≫ t = s ≫ m) (k : m ≫ z = v ≫ r) :
    l ≫ t ≫ z = (s ≫ v) ≫ r := by
  rw [← Category.assoc,h,Category.assoc,k,Category.assoc]

theorem transport {C D : Type*} [Category* C] [Category* D] [Abelian D]
    {F G : C ⥤ CochainComplex D ℕ} (t : F ≅ G) {A B : C} (b : A ⟶ B) :
    homologyMap (F.map b) q ≫ ((homologyFunctor D _ q).mapIso (t.app B)).hom =
      ((homologyFunctor D _ q).mapIso (t.app A)).hom ≫ homologyMap (G.map b) q := by
  change homologyMap _ q ≫ homologyMap (t.hom.app B) q =
    homologyMap (t.hom.app A) q ≫ homologyMap _ q
  rw [← homologyMap_comp,← homologyMap_comp,t.hom.naturality]

theorem derived_natural (d : T ⋙ resF U S ≅ resF P R ⋙ W) :
    (resF U S).map ((T.rightDerived q).map w) ≫ (derived P U T W d N q).hom =
      (derived P U T W d M q).hom ≫ (W.rightDerived q).map ((resF P R).map w) := by
  let I := injectiveResolution M
  let J := injectiveResolution N
  let φ := desc w J I
  have e := desc_commutes_zero w J I
  let c := ComplexShape.up ℕ
  let L := T.mapHomologicalComplex c ⋙ (resF U S).mapHomologicalComplex c
  let H := (resF P R).mapHomologicalComplex c ⋙ W.mapHomologicalComplex c
  let v : L ≅ H := Functor.mapHomologicalComplexCompIso d c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (resF P R ⋙ W)) c).symm
  have h₁ := restrict_derived w q U T I J φ e
  have h₂ := restrict_homology q U ((T.mapHomologicalComplex _).map φ)
  have h₃ := transport q v φ
  have h₄ := isoRightDerivedObj_inv_naturality ((resF P R).map w)
    (resolution P I) (resolution P J) (((resF P R).mapHomologicalComplex _).map φ)
    (resolution_comm w P I J φ e) W q
  exact compose h₁ (compose h₂ (compose h₃ h₄.symm))

variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

theorem open_natural :
    (resF U S).map (((direct σ).rightDerived q).map w) ≫ (open_base_change σ U N q).hom =
      (open_base_change σ U M q).hom ≫ ((direct (partHom σ U)).rightDerived q).map
        ((resF (pre f U) R).map w) :=
  derived_natural w q U _ _ _ (commute σ U)

theorem open_inverse :
    ((direct (partHom σ U)).rightDerived q).map ((resF (pre f U) R).map w) ≫
        (open_base_change σ U N q).inv =
      (open_base_change σ U M q).inv ≫ (resF U S).map (((direct σ).rightDerived q).map w) := by
  rw [← cancel_mono (open_base_change σ U N q).hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,Category.assoc,open_natural,Iso.inv_hom_id_assoc]
end Oka.Grauert.FormalLifts
