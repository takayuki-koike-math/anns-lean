module

public import Oka.BundleMapHomology

/-! The fibre rank of homology measures the defect of exactness at the middle term. -/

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

theorem homology_balance (u : ConstantRank (Y := Y) C.f) (v : ConstantRank (Y := Y) C.g)
    (y : Y) :
    fibreRank C.homology y + fibreRank (Abelian.image C.f) y = fibreRank (kernel C.g) y := by
  have t := descent_rank u v
  have a := t.rank_nullity y
  have b := t.rank_corank y
  have c := u.rank_corank y
  have d := v.rank_nullity y
  have e := v.rank_corank y
  have g := ResidueRank.size_iso (Y := Y) (descentIso C) y
  have h := ResidueRank.size_iso (Y := Y) C.homologyIsoKernelDesc y
  simp only [fibreRank,ResidueRank.corank,descent] at a b c d e g h ⊢
  omega

theorem rank_homology (u : ConstantRank (Y := Y) C.f) (v : ConstantRank (Y := Y) C.g)
    (y : Y) :
    fibreRank C.homology y + fibreRank (Abelian.image C.f) y +
      fibreRank (Abelian.image C.g) y = fibreRank C.X₂ y := by
  rw [homology_balance u v,← v.rank_nullity]
end Oka.Grauert.AnalyticSpace.BundleMap
