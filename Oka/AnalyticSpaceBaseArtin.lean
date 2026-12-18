module

public import Oka.AnalyticSpaceBaseLift
public import Oka.SquareArtinTests

/-! Analytic cartesian squares pass the local Artin and jet tests without extra hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

open TraceTensor BaseSquare

theorem along (f : X ⟶ Y) (p : Y) (x : Fiber f.base p) :
    alongHom f.lift.σ p x = f.atPoint x.val (show f.base x.val = p from x.property) := by
  obtain ⟨x,e⟩ := x
  change f.base x = p at e
  subst p
  rfl

theorem artin_test (p : Z) (z : Fiber g.base p) :
    ArtinTest f.lift g.lift k.lift (commutes sq.w) p z := by
  obtain ⟨w,e⟩ := z
  change g.base w = p at e
  subst p
  intro C _ _ _ α β l r h
  let x := BaseSquare.onFibre (commutes sq.w) (g.base w) ⟨w,rfl⟩
  have t (s) : α (alongHom f.lift.σ (k.base (g.base w)) x s) =
      β (k.stalkMap (g.base w) s) := h s
  obtain ⟨γ,a,b⟩ := lifts sq w (base_apply sq.w w) α β l r (fun s =>
    (congrArg α (DFunLike.congr_fun (along f (k.base (g.base w)) x).symm s)).trans (t s))
  exact ⟨γ,a,b⟩

theorem artin (p : Z) : ArtinFibre f.lift g.lift k.lift (commutes sq.w) p :=
  ⟨bijective sq p,fun z => (fibre_rings sq p z).2,artin_test sq p⟩

theorem jets (p : Z) : JetSquare f.lift g.lift k.lift (commutes sq.w) p :=
  jets_of_artin _ _ _ _ _ X.atlas Y.atlas Z.atlas (artin sq p)
end BaseChange
end Oka.Grauert.AnalyticSpace
