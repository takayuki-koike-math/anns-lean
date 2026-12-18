module

public import Oka.GenericCohomologyTheorem
public import Oka.AnalyticSetsIdentity

/-! On an irreducible base all good fibres have identical cohomological dimensions. The common ranks are minimal among residue dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness AnalyticSets
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n : ℕ}
variable {E F : Set Y} {U : Opens Y}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (r : Irreducible Y.A univ)
include h m r

theorem least (t : y ∉ exceptional f M) (q : ℕ) (z : Y) :
    dimension f M q y ≤ LocalRank.size Y.T Y.scalars ((image f q).obj M) z := by
  have e := LocalRank.analytic Y.T Y.scalars _ Y.atlas (RingHom.ext (reduce_constant Y))
    (on_support f h m q) (dimension f M q y)
  refine r.identity Y.atlas (analytic_univ _) e (mem_univ y) ?_ (mem_univ z)
  filter_upwards [((analytic h m).closed.isOpen_compl).mem_nhds t,locally_constant h m t]
    with v l w _
  exact ((w q).symm.trans (rank h m l q)).le

theorem equal {z : Y} (t : y ∉ exceptional f M) (l : z ∉ exceptional f M) (q : ℕ) :
    dimension f M q y = dimension f M q z := by
  apply le_antisymm
  · exact (least h m r t q z).trans (rank h m l q).symm.le
  exact (least h m r l q y).trans (rank h m t q).symm.le

theorem irreducible (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    ∃ p : ℕ → ℕ, (∃ n, ∀ q ≥ n, p q = 0) ∧
      (exceptional f M)ᶜ.Nonempty ∧
      ∀ y ∉ exceptional f M, (fun q => dimension f M q y) = p := by
  obtain ⟨_,_,t⟩ := (dense h m b).inter_open_nonempty _ isOpen_univ r.1
  obtain ⟨_,_,_,w,_,_⟩ := window h m t
  exact ⟨_,w,⟨_,t⟩,fun _ l => funext (equal h m r l t)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
