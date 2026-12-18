module

public import Oka.TopDegreeSpecialization
public import Oka.AnalyticRankLocus
public import Oka.ConstantRank
public import Oka.FibreDimensionDirect

/-! Variation at any point where the fibre of the support has dimension at most q. -/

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

open AnalyticDimension
variable {y : Y}
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
include h m b

open FibreDimension

theorem near_bound : ∀ᶠ z in 𝓝 y, Bounded X.A (moduleSupport M ∩ Fiber f.base z) q := by
  have e := not_jumpOn f (support_analytic_thickening X.T X.atlas m)
  filter_upwards [(FibreDimension.support_analytic h m (q+1)).closed.isOpen_compl.mem_nhds
    ((e y q).mpr b)] with z hz
  exact (e z q).mp hz

theorem near_rank : Cohomology.dimension f M q =ᶠ[𝓝 y]
    LocalRank.size Y.T Y.scalars ((image f q).obj M) :=
  (near_bound h m b).mono fun _ bz => rank h m bz

theorem fibre_upper : ∀ᶠ z in 𝓝 y, Cohomology.dimension f M q z ≤ Cohomology.dimension f M q y := by
  filter_upwards [near_rank h m b, LocalRank.upper Y.T Y.scalars _ Y.atlas
    (RingHom.ext Y.reduce_constant) (on_support f h m q) y] with z e l
  rw [e,rank h m b]
  exact l

theorem constant_iff (r : ℕ) (t : ∀ U, Function.Injective (Y.T.map U)) :
    (∀ᶠ z in 𝓝 y, Cohomology.dimension f M q z = r) ↔
      LocalRank.FreeNear ((image f q).obj M) y r := by
  rw [← LocalRank.constant_iff Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    t (on_support f h m q).1 r]
  exact Filter.eventually_congr ((near_rank h m b).mono fun _ e => by rw [e])

omit b in
theorem jump (u : Bound f M q) (r : ℕ) :
    AnalyticSubset Y.A {z | r ≤ Cohomology.dimension f M q z} := by
  rw [show Cohomology.dimension f M q =
    LocalRank.size Y.T Y.scalars ((image f q).obj M) from funext fun z => rank h m (u z)]
  exact LocalRank.analytic Y.T Y.scalars _ Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q) r
end Oka.Grauert.AnalyticSpace.TopDegree
