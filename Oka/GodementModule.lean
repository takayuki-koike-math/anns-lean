module

public import Oka.StalkModuleFinite
public import Oka.ComplexNakayama
public import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! Discontinuous families of germs as a sheaf of modules. The underlying sets follow ANNS II.3.79 (DiscontinuousGerms). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N P : SheafOfModules.{0} R}

abbrev family (U : Opens X) := ∀ x : U, G d M x.val

abbrev atPoint (U : Opens X) (x : U) : Module (Coeff R U) (G d M x.val) :=
  let _ := StalkModule.structureAt d M x.val
  Module.compHom _ (StalkRing.germ R x.property)

def obj (U : Opens X) : ModuleCat.{0} (Coeff R U) :=
  let _ : ∀ x : U, Module (Coeff R U) (G d M x.val) := atPoint d M U
  ModuleCat.of _ (family d M U)

theorem smul (U : Opens X) (a : Coeff R U) (s : obj d M U) (x : U) :
    (show family d M U from a • s) x =
      act (StalkRing.germ R x.property a) ((show family d M U from s) x) := rfl

def presheaf : PresheafOfModules.{0} R.obj where
  obj U := obj d M U.unop
  map {U V} i := ModuleCat.ofHom (X := obj d M U.unop)
    (Y := (ModuleCat.restrictScalars (R.obj.map i).hom).obj (obj d M V.unop))
    { toFun := fun s => (show family d M V.unop from fun x => (show family d M U.unop from s) ⟨x.val,i.unop.le x.property⟩)
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a s
        funext x
        change act (StalkRing.germ R (i.unop.le x.property) a)
            ((show family d M U.unop from s) ⟨x.val,i.unop.le x.property⟩) =
          act (StalkRing.germ R x.property (ρ R i.unop.le a))
            ((show family d M U.unop from s) ⟨x.val,i.unop.le x.property⟩)
        rw [StalkRing.restrict] }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def sheaf : SheafOfModules.{0} R where
  val := presheaf d M
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of X) (presheaf d M).presheaf).mpr
    exact TopCat.Presheaf.toTypes_isSheaf (TopCat.of X) (fun x => G d M x)

def sections (U : Opens X) : Sec (sheaf d M) U ≃+ family d M U := AddEquiv.refl _

theorem sections_res (i : V ≤ U) (s : Sec (sheaf d M) U) (x : V) :
    sections d M V (rst _ i s) x = sections d M U s ⟨x.val,i x.property⟩ := rfl
end Oka.Grauert.Godement
