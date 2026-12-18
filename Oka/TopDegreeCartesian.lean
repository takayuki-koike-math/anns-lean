module

public import Oka.TopDegreeTransport
public import Oka.TopDegreeAugmented
public import Oka.FibreDimensionCartesianLocus

/-! Fibre bounds, thresholds and support after arbitrary analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension FibreDimension BaseChange
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (sq : IsPullback j g f k)

include m sq

theorem pulled_bound (z : Z) (q : ℕ) :
    Bounded W.A (moduleSupport ((pull j).obj M) ∩ Fiber g.base z) q ↔
      Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q := by
  rw [support_pull j m.1]
  exact bounded_pull sq (support_analytic_thickening X.T X.atlas m) z q

theorem reflect (s : Function.Surjective k.base) :
    Bound g ((pull j).obj M) q ↔ Bound f M q := by
  refine ⟨fun b y => ?_,fun b => b.pull m sq⟩
  obtain ⟨z,rfl⟩ := s y
  exact (pulled_bound m sq z q).mp (b z)

include h

theorem high_pull (q r : ℕ) :
    high g ((pull j).obj M) q r = k.base ⁻¹' high f M q r := by
  rw [high,high,level_pull h sq,support_pull j m.1,
    jumpOn_pull sq (support_analytic_thickening X.T X.atlas m),Set.preimage_union]

variable {z : Z} (b : Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q)
include b

theorem pulled_size :
    LocalRank.size Z.T Z.scalars ((image g q).obj ((pull j).obj M)) z =
      LocalRank.size Y.T Y.scalars ((image f q).obj M) (k.base z) := by
  rw [← rank (proper_module sq h) (coherent_pull j m) (on_pullback sq m z b),
    dimension_pull h sq,rank h m b]

theorem pulled_mem :
    z ∈ moduleSupport ((image g q).obj ((pull j).obj M)) ↔
      k.base z ∈ moduleSupport ((image f q).obj M) := by
  apply not_iff_not.mp
  rw [← zero_iff (proper_module sq h) (coherent_pull j m) (on_pullback sq m z b),
    dimension_pull h sq,zero_iff h m b]

omit b in
theorem support_eq (t : ∀ z : Z, Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q) :
    moduleSupport ((image g q).obj ((pull j).obj M)) =
      k.base ⁻¹' moduleSupport ((image f q).obj M) :=
  Set.ext fun z => pulled_mem h m sq (t z)
end Oka.Grauert.AnalyticSpace.TopDegree
