module

public import Oka.GodementEmbedding
public import Oka.StalkPowerBound

/-! Functoriality of the embedding into discontinuous germs, as a transformation of module-valued functors. -/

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

variable {M}

def map (v : M ⟶ N) : sheaf d M ⟶ sheaf d N where
  val := {
    app U := ModuleCat.ofHom (X := (sheaf d M).val.obj U) (Y := (sheaf d N).val.obj U)
      { toFun s := (show family d N U.unop from
            fun x => morph d x.val v (sections d M U.unop s x))
        map_add' := fun s t => funext fun x => map_add (morph d x.val v)
          (sections d M U.unop s x) (sections d M U.unop t x)
        map_smul' := fun a s => funext fun x =>
          act_natural d x.val v (StalkRing.germ R x.property a) (sections d M U.unop s x) }
    naturality := by intro U V i; ext s; rfl }

theorem map_apply (v : M ⟶ N) (s : Sec (sheaf d M) U) (x : U) :
    sections d N U (action (map d v) U s) x =
      morph d x.val v (sections d M U s x) := rfl

@[reassoc]
theorem natural (v : M ⟶ N) :
    insert d M ≫ map d v = v ≫ insert d N := by
  ext U s
  apply (sections d N U.unop).injective
  funext x
  exact morph_germ d v x.property s

def functor : SheafOfModules.{0} R ⥤ SheafOfModules.{0} R where
  obj L := sheaf d L
  map := map d
  map_id L := by
    ext U s
    apply (sections d L U.unop).injective
    funext x
    exact ComplexStalk.id d (sections d L U.unop s x)
  map_comp {L K P} a b := by
    ext U s
    apply (sections d P U.unop).injective
    funext x
    exact ComplexStalk.comp d a b (sections d L U.unop s x)

def unit : 𝟭 (SheafOfModules.{0} R) ⟶ functor d where
  app M := insert d M
  naturality _ _ v := (natural d v).symm
end Oka.Grauert.Godement
