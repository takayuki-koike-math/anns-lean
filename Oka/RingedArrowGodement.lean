module

public import Oka.RingedArrowSemilinear

/-! A map into the direct image induces a cross-space arrow of discontinuous-germ sheaves, without flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

def discontinuous : Godement.sheaf c M ⟶ push σ (Godement.sheaf d N) where
  val := {
    app U := ModuleCat.ofHom (X := (Godement.sheaf c M).val.obj U)
      (Y := (push σ (Godement.sheaf d N)).val.obj U)
      { toFun s := (show Godement.family d N (pre f U.unop) from
          fun y => stalkMap σ c d y.val v
            (Godement.sections c M U.unop s ⟨f y.val,y.property⟩))
        map_add' := by
          intro s t
          funext y
          exact map_add (stalkMap σ c d y.val v)
            (Godement.sections c M U.unop s ⟨f y.val,y.property⟩)
            (Godement.sections c M U.unop t ⟨f y.val,y.property⟩)
        map_smul' := by
          intro a s
          funext y
          have h : f y.val ∈ U.unop := y.property
          have e := on_act σ c d y.val v (StalkRing.germ S h a)
            (Godement.sections c M U.unop s ⟨f y.val,h⟩)
          rw [scalar_germ] at e
          exact e }
    naturality := by intro U V i; ext s; rfl }

theorem discontinuous_apply (s : Sec (Godement.sheaf c M) U) (y : pre f U) :
    Godement.sections d N (pre f U)
      (upstairs σ _ U (action (discontinuous σ c d v) U s)) y =
        stalkMap σ c d y.val v (Godement.sections c M U s ⟨f y.val,y.property⟩) := rfl

@[reassoc]
theorem insert :
    Godement.insert c M ≫ discontinuous σ c d v = v ≫ (direct σ).map (Godement.insert d N) := by
  ext U s
  funext y
  exact on_germ σ c d y.val v (show f y.val ∈ U.unop from y.property) s

theorem discontinuous_natural (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
    (e : a ≫ w = v ≫ (direct σ).map b) :
    Godement.map c a ≫ discontinuous σ c d w =
      discontinuous σ c d v ≫ (direct σ).map (Godement.map d b) := by
  ext U s
  funext y
  exact natural σ c d y.val v a b w e (Godement.sections c M U.unop s ⟨f y.val,y.property⟩)
end Oka.Grauert.Ringed
