module

public import Oka.BundleMapImage
public import Oka.ResidueRankCokernel

/-! Rank additivity for exact sequences and the canonical factorization of a constant-rank map. -/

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

abbrev fibreRank (P : SheafOfModules.{0} Y.R) := LocalRank.size Y.T Y.scalars P

theorem point_rank (P : SheafOfModules.{0} Y.R) (y : Y) :
    fibreRank P y = Module.finrank ℂ (G pt.scalars ((pull (pointIn y)).obj P) star) :=
  (residueEquiv (pointIn y) star P).finrank_eq

theorem rank_add {u : P ⟶ Q} {v : Q ⟶ A} {e : u ≫ v = 0}
    (s : (ShortComplex.mk u v e).ShortExact) (p : Q.IsFiniteType)
    (a : LocalRank.FlatAt Y.T Y.scalars A y) :
    fibreRank Q y = fibreRank P y + fibreRank A y := by
  let i := pointIn y
  let _ := LocalRank.finite Y.T Y.scalars Q (i.base star) Y.atlas (RingHom.ext Y.reduce_constant) p
  let _ : FiniteDimensional ℂ (G pt.scalars ((ShortComplex.mk u v e).map (pull i)).X₂ star) :=
    (residueEquiv i star Q).finiteDimensional
  rw [point_rank,point_rank,point_rank]
  exact (ComplexStalk.short pt.scalars star (pull_short (pointIn y) s (fun _ => a))).dimension

theorem ConstantRank.rank_nullity (t : ConstantRank (Y := Y) v) (y : Y) :
    fibreRank P y = fibreRank (kernel v) y + fibreRank (Abelian.image v) y :=
  rank_add (u := kernel.ι v) (v := Abelian.factorThruImage v) (short_before v) t.source.coherent.1 (t.image.flat y)

theorem ConstantRank.rank_corank (t : ConstantRank (Y := Y) v) (y : Y) :
    fibreRank Q y = fibreRank (Abelian.image v) y + ResidueRank.corank v y :=
  rank_add (u := Abelian.image.ι v) (v := cokernel.π v) (short_after v) t.target.coherent.1 (t.quotient.flat y)
end Oka.Grauert.AnalyticSpace.BundleMap
