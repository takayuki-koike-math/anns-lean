module

public import Oka.GodementModule

/-! Discontinuous sections of an arbitrary family of modules over the local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PointFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable {M N : SheafOfModules.{0} R}
variable (E : ∀ x : X, ModuleCat.{0} (StalkRing.stalk R x))

abbrev family (U : Opens X) := ∀ x : U, E x.val

abbrev atPoint (U : Opens X) (x : U) : Module (Coeff R U) (E x.val) :=
  Module.compHom _ (StalkRing.germ R x.property)

def obj (U : Opens X) : ModuleCat.{0} (Coeff R U) :=
  let _ : ∀ x : U, Module (Coeff R U) (E x.val) := atPoint E U
  ModuleCat.of _ (family E U)

theorem smul (U : Opens X) (a : Coeff R U) (s : obj E U) (x : U) :
    (show family E U from a • s) x =
      (StalkRing.germ R x.property a) • ((show family E U from s) x) := rfl

def presheaf : PresheafOfModules.{0} R.obj where
  obj U := obj E U.unop
  map {U V} i := ModuleCat.ofHom (X := obj E U.unop)
    (Y := (ModuleCat.restrictScalars (R.obj.map i).hom).obj (obj E V.unop))
    { toFun := fun s => (show family E V.unop from fun x => (show family E U.unop from s) ⟨x.val,i.unop.le x.property⟩)
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a s
        funext x
        change (StalkRing.germ R (i.unop.le x.property) a) •
            ((show family E U.unop from s) ⟨x.val,i.unop.le x.property⟩) =
          (StalkRing.germ R x.property (ρ R i.unop.le a)) •
            ((show family E U.unop from s) ⟨x.val,i.unop.le x.property⟩)
        rw [StalkRing.restrict] }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def sheaf : SheafOfModules.{0} R where
  val := presheaf E
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of X) (presheaf E).presheaf).mpr
    exact TopCat.Presheaf.toTypes_isSheaf (TopCat.of X) (fun x => ↥(E x))

def sections (U : Opens X) : Sec (sheaf E) U ≃+ family E U := AddEquiv.refl _

theorem sections_res (i : V ≤ U) (s : Sec (sheaf E) U) (x : V) :
    sections E V (rst _ i s) x = sections E U s ⟨x.val,i x.property⟩ := rfl
end Oka.Grauert.PointFamily
