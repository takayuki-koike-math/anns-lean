module

public import Oka.FibreCohomologyBasePoint
public import Oka.FibreCohomologyDimensions

/-! Rank, nullity and cokernel dimension of the actual fibre cohomology maps are preserved by arbitrary base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable (s : IsPullback j g f k) (u : M ⟶ N)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)

include s h m l n

theorem cokernels_pull (z : Z) :
    cokernels g ((pull j).map u) z = cokernels f u (k.base z) := by
  funext q
  have := changePoint_iso s q z h m
  have := changePoint_iso s q z l n
  exact (corank_iso _ _ (asIso ((changePoint s q z).app M))
    (asIso ((changePoint s q z).app N)) (changePoint_natural s q z u) star).symm

theorem images_pull (z : Z) :
    images g ((pull j).map u) z = images f u (k.base z) := by
  funext q
  have d := balance ((pull j).map u) (proper_module s l) (coherent_pull j n) z q
  rw [cokernels_pull s u h m l n,TopDegree.dimension_pull l s] at d
  exact Nat.add_left_cancel (d.trans (balance u l n _ q).symm)

theorem nullities_pull (z : Z) :
    nullities g ((pull j).map u) z = nullities f u (k.base z) := by
  funext q
  have d := nullity ((pull j).map u) (proper_module s h) (coherent_pull j m) z q
  rw [images_pull s u h m l n,TopDegree.dimension_pull h s] at d
  exact Nat.add_left_cancel (d.trans (nullity u h m _ q).symm)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
