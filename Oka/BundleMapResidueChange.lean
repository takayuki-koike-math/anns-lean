module

public import Oka.BundleMapResiduePull

/-! Isomorphisms of residue arrows and detection after an arbitrary change of base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank RegularSequence CategoryTheory.Limits Cohomology.FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {R S : SheafOfModules.{0} Z.R} {v : P ⟶ Q} {w : R ⟶ S}

section
variable {C : Type 1} [Category.{0} C] {P Q A B : C}
theorem square_iff {v : P ⟶ Q} {w : A ⟶ B} {a : P ⟶ A} {b : Q ⟶ B} [IsIso a] [IsIso b]
    (e : v ≫ b = a ≫ w) : IsIso v ↔ IsIso w :=
  ⟨fun _ => IsIso.of_isIso_fac_left e.symm,fun _ => IsIso.of_isIso_fac_right e⟩
end

theorem pull_iso_iff (k : Z ⟶ Y) (v : P ⟶ Q) (z : Z) :
    IsIso ((residueFunctor z).map ((pull k).map v)) ↔
      IsIso ((residueFunctor (k.base z)).map v) :=
  square_iff ((residuePullIso k z).hom.naturality v)

theorem Change.residue_iff (e : Change k v w) (z : Z) :
    IsIso ((residueFunctor z).map w) ↔ IsIso ((residueFunctor (k.base z)).map v) := by
  have a := congrArg ((residueFunctor z).map) e.comm
  rw [Functor.map_comp,Functor.map_comp] at a
  exact (square_iff a).symm.trans (pull_iso_iff k v z)

theorem Change.iso_iff (e : Change k v w)
    (m : FiniteLocallyFree (Y := Y) P) (n : FiniteLocallyFree (Y := Y) Q) :
    IsIso w ↔ ∀ z : Z, IsIso ((residueFunctor (k.base z)).map v) :=
  (iso_iff_residue ((m.pullback k).of_iso e.left) ((n.pullback k).of_iso e.right)).trans
    (forall_congr' e.residue_iff)
end Oka.Grauert.AnalyticSpace.BundleMap
