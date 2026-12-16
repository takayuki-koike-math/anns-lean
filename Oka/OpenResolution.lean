module

public import Oka.OpenInjective
public import Oka.GrauertDerived

/-! An explicit injective resolution after restriction and the comparison of derived functors for a commuting square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein SiteSections
open Stein.Open
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V W T : Opens Y}
variable {F H : SheafOfModules.{0} R} {M N : SheafOfModules.{0} (ring U R)} {S P : Opens U}


abbrev resF (U : Opens Y) (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) :=
  SheafOfModules.pushforward.{0} (F := inc U) (R := R) (𝟙 (ring U R))

scoped instance res_add (U : Opens Y) (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) :
    (resF U R).Additive where
  map_add := by intros; rfl

theorem exact_restrict (U : Opens Y) (L : ShortComplex (SheafOfModules.{0} R)) (h : L.Exact) :
    (L.map (resF U R)).Exact := by
  apply (Transfer.exact_iff _).mpr
  intro S x hx p hp
  obtain ⟨V,i,hv,y,hy⟩ := (Transfer.exact_iff _).mp h (up U S) x hx p ((up_mem U p).mpr hp)
  refine ⟨down U V,lift U i,hv,rst L.X₁ (Open.cut U V) y,?_⟩
  change action L.f _ (rst _ _ _) = rst L.X₂ (up_mono U (lift U i)) x
  rw [action_res,hy,rst_rst]

theorem preserves (U : Opens Y) (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) :
    (resF U R).PreservesHomology :=
  ((resF U R).exact_tfae.out 2 3).mp (exact_restrict U)

def resolution (U : Opens Y) (J : InjectiveResolution F) :
    InjectiveResolution (restrict U F) := by
  let r := resF U R
  haveI : r.PreservesHomology := preserves U R
  let c := ComplexShape.up ℕ
  let i := (HomologicalComplex.singleMapHomologicalComplex r c 0).inv.app F
  exact { cocomplex := (r.mapHomologicalComplex c).obj J.cocomplex
          injective := fun n => on_open U (J.cocomplex.X n)
          ι := i ≫ (r.mapHomologicalComplex c).map J.ι
          quasiIso := by
            have : QuasiIso ((r.mapHomologicalComplex c).map J.ι) := by infer_instance
            have : QuasiIso i := by dsimp only [i]; infer_instance
            infer_instance }

section
variable {X : Type} [TopologicalSpace X]
variable {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (D : Opens X) (U : Opens Y)
variable (T : SheafOfModules.{0} A ⥤ SheafOfModules.{0} R) [T.Additive]
variable (W : SheafOfModules.{0} (ring D A) ⥤ SheafOfModules.{0} (ring U R)) [W.Additive]

def derived (e : T ⋙ resF U R ≅ resF D A ⋙ W) (L : SheafOfModules.{0} A) (q : ℕ) :
    restrict U ((T.rightDerived q).obj L) ≅ (W.rightDerived q).obj (restrict D L) := by
  let c := ComplexShape.up ℕ
  let J := injectiveResolution L
  haveI := preserves U R
  let K := (T.mapHomologicalComplex c).obj J.cocomplex
  let E := T.mapHomologicalComplex c ⋙ (resF U R).mapHomologicalComplex c
  let G := (resF D A).mapHomologicalComplex c ⋙ W.mapHomologicalComplex c
  let t : E ≅ G := Functor.mapHomologicalComplexCompIso e c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (resF D A ⋙ W)) c).symm
  exact (resF U R).mapIso (J.isoRightDerivedObj T q) ≪≫
    ((K.sc q).mapHomologyIso (resF U R)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ c q).mapIso (t.app J.cocomplex) ≪≫
    ((resolution D J).isoRightDerivedObj W q).symm

end

end Oka.Grauert.Locality
