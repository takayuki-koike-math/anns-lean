module

public import Oka.GenericCohomologyStable
public import Oka.LocalBaseTransport
public import Oka.ResidueRankCokernel

/-! Transfer of the good locus along isomorphisms of coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 168000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt

theorem flat_of_iso (e : M ≅ N) (x : X) :
    FlatOver f.lift M X.scalars x ↔ FlatOver f.lift N X.scalars x := by
  let _ := Module.compHom (G X.scalars M x) (f.stalkMap x)
  let _ := Module.compHom (G X.scalars N x) (f.stalkMap x)
  exact LocalBase.flat_congr (R := Y.LocalRing (f.base x)) (S := Y.LocalRing (f.base x))
    (M := G X.scalars M x) (N := G X.scalars N x)
    (RingEquiv.refl _) (ResidueRank.stalkIso e x).toAddEquiv
    (fun r w => StalkModule.act_natural X.scalars x e.hom (f.stalkMap x r) w)

theorem free_of_iso (e : M ≅ N) (x : X) (t : LocalRank.FreeNear M x r) :
    LocalRank.FreeNear N x r := by
  obtain ⟨U,k,I,d,j,⟨w⟩⟩ := t
  exact ⟨U,k,I,d,j,⟨((SheafOfModules.overFunctor X.R U).mapIso e.symm) ≪≫ w⟩⟩

theorem of_iso (e : M ≅ N) (t : y ∉ exceptional f M) : y ∉ exceptional f N := by
  obtain ⟨l,w⟩ := (outside _ _ _).mp t
  apply (outside _ _ _).mpr
  refine ⟨fun x hx => (flat_of_iso e x).mp (l x hx),?_⟩
  intro q
  obtain ⟨r,u⟩ := w q
  exact ⟨r,free_of_iso ((image f q).mapIso e) y u⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
