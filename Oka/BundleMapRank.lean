module

public import Oka.BundleMapFree
public import Oka.GenericCohomologyTransport
public import Oka.FiniteGrauert

/-! Constant rank over arbitrary analytic spaces via local freeness of the cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {v : P ⟶ Q} {w : A ⟶ B}

theorem FiniteLocallyFree.of_iso (m : FiniteLocallyFree (Y := Y) P) (e : P ≅ Q) :
    FiniteLocallyFree (Y := Y) Q :=
  ⟨coherent_via_iso e.symm m.coherent,fun y =>
    LocalRank.free_of_near _ _ _ (Cohomology.Generic.free_of_iso e y (m.near y))⟩

theorem FiniteLocallyFree.flat (m : FiniteLocallyFree (Y := Y) P) (y : Y) :
    LocalRank.FlatAt Y.T Y.scalars P y := by
  let _ : Module.Free (Y.LocalRing y) (G Y.scalars P y) := m.free y
  exact inferInstanceAs (Module.Flat (Y.LocalRing y) (G Y.scalars P y))

structure ConstantRank (v : P ⟶ Q) : Prop where
  source : FiniteLocallyFree (Y := Y) P
  target : FiniteLocallyFree (Y := Y) Q
  quotient : FiniteLocallyFree (Y := Y) (cokernel v)

theorem constant_iff (r : ∀ y : Y, IsReduced (Y.LocalRing y))
    (p : FiniteLocallyFree (Y := Y) P) (q : FiniteLocallyFree (Y := Y) Q) :
    ConstantRank (Y := Y) v ↔ IsLocallyConstant (ResidueRank.corank v) :=
  ⟨fun t => t.quotient.locally_constant, fun t => ⟨p,q,(free_iff_constant r
    (cokernel_coherent v p.coherent.1 q.coherent)).mpr t⟩⟩

variable (t : ConstantRank (Y := Y) v)
include t

theorem ConstantRank.image : FiniteLocallyFree (Y := Y) (Abelian.image v) :=
  FiniteLocallyFree.left (short_after v)
    (kernel_coherent _ t.target.coherent t.quotient.coherent) t.target t.quotient

theorem ConstantRank.kernel_free : FiniteLocallyFree (Y := Y) (kernel v) :=
  FiniteLocallyFree.left (short_before v)
    (kernel_coherent v t.source.coherent t.target.coherent) t.source t.image

theorem ConstantRank.pullback (k : Z ⟶ Y) :
    ConstantRank (Y := Z) ((pull k).map v) :=
  ⟨t.source.pullback k,t.target.pullback k,
    (t.quotient.pullback k).of_iso (PreservesCokernel.iso (pull k) v)⟩

theorem ConstantRank.transport (e : P ≅ A) (l : Q ≅ B) (h : v ≫ l.hom = e.hom ≫ w) :
    ConstantRank (Y := Y) w :=
  ⟨t.source.of_iso e,t.target.of_iso l,t.quotient.of_iso (cokernel.mapIso v w e l h)⟩
end Oka.Grauert.AnalyticSpace.BundleMap
