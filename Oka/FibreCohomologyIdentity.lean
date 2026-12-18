module

public import Oka.FibreCohomologyPasting

/-! Change along an identity square as a natural transformation of higher direct image functors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {d : T ⟶ W} {c : T ⟶ X} {p : T ⟶ Z} {l : Z ⟶ Y}

def composeIso (j : W ⟶ X) (a : T ⟶ W) : pull (a ≫ j) ≅ pull j ⋙ pull a :=
  NatIso.ofComponents (pullCompose j a) (fun u => pullCompose_natural a u)

def idChange (w : IsPullback d p g (𝟙 Z)) (q : ℕ) : image g q ⟶ pull d ⋙ image p q where
  app L := (pullIdentity Z).inv.app ((image g q).obj L) ≫ change w q L
  naturality A B v := by
    have e := (pullIdentity Z).inv.naturality ((image g q).map v)
    change (image g q).map v ≫ _ = _ at e
    rw [← Category.assoc,e,Category.assoc,BaseChange.natural w]
    exact (Category.assoc _ _ _).symm

theorem idChange_iso (w : IsPullback d p g (𝟙 Z)) (q : ℕ)
    {L : SheafOfModules.{0} W.R} (h : ProperSupport g.base L) (m : Coherent W.R L) :
    IsIso ((idChange w q).app L) := by
  have := flat_change w h m (open_flat (OpenImmersion.identity Z)) q
  change IsIso ((pullIdentity Z).inv.app ((image g q).obj L) ≫ change w q L)
  infer_instance

def align (j : W ⟶ X) (d : T ⟶ W) (e : d ≫ j = c) : pull j ⋙ pull d ≅ pull c :=
  (composeIso j d).symm ≪≫ eqToIso (congrArg pull e)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
