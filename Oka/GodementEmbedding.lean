module

public import Oka.GodementModule

/-! The canonical monomorphism into a flasque module having no new support. -/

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

def insert : M ⟶ sheaf d M where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (sheaf d M).val.obj U)
      { toFun s := (show family d M U.unop from fun x => germ d M x.property s)
        map_add' s t := funext fun x => at_add d x.property s t
        map_smul' a s := funext fun x => (act_germ d M x.property a s).symm }
    naturality := by
      intro U V i
      ext s
      funext x
      exact at_res d i.unop.le x.property s }

theorem insert_apply (s : Sec M U) (x : U) :
    sections d M U (action (insert d M) U s) x = germ d M x.property s := rfl

theorem injective (U : Opens X) : Function.Injective (action (insert d M) U) := by
  intro s t e
  have h (x : U) : germ d M x.property s = germ d M x.property t :=
    congrFun (congrArg (sections d M U) e) x
  choose V hv i j r using fun x => common (h x)
  exact local_eq M i (fun x hx => ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩) _ _ r

instance insert_mono : Mono (insert d M) where
  right_cancellation := by
    intro L a b h
    ext U s
    apply injective d M U.unop
    exact congrArg (fun v => action v U.unop s) h

theorem extend (i : V ≤ U) : Function.Surjective (rst (sheaf d M) i) := by
  intro s
  let t : family d M U := fun x => if h : x.val ∈ V then sections d M V s ⟨x.val,h⟩ else 0
  refine ⟨(sections d M U).symm t,(sections d M V).injective ?_⟩
  funext x
  rw [sections_res,AddEquiv.apply_symm_apply]
  exact dite_eq_left x.property

theorem flasque : TopCat.Sheaf.IsFlasque (under (sheaf d M)) where
  epi {_ _} i := (AddCommGrpCat.epi_iff_surjective _).mpr (extend d M i.unop.le)

theorem support : moduleSupport (sheaf d M) ⊆ moduleSupport M := by
  apply support_le
  intro U i s
  apply (sections d M U).injective
  rw [map_zero]
  funext x
  exact ComplexStalk.germ_zero d (i x.property) _
end Oka.Grauert.Godement
