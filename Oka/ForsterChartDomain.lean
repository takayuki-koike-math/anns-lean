module

public import Oka.ForsterChartGerm

/-! Choosing a smaller source patch above a relatively compact open part of the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank StalkModule
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {U Q : Opens X} {V W : Opens Y} {I : Type} [Fintype I]

namespace Direct

theorem source {D : Opens Y} {L : Opens V} (j : OpenPart.space U ⟶ OpenPart.space V)
    (l : D ≤ Open.up V L) (p : U) (h : (j.base p).val ∈ D) :
    ∃ (Q : Opens X) (i : Q ≤ U), p.val ∈ Q ∧
      (∀ q : Q, (OpenPart.restrict i ≫ j ≫ OpenPart.inclusion V).base q ∈ D) ∧
      (∀ q : Q, j.base (⟨q.val,i q.property⟩ : U) ∈ L) := by
  let f := j ≫ OpenPart.inclusion V
  let Q := Open.up U (pre f.base D)
  let i : Q ≤ U := Open.up_le U
  have k (q : Q) : f.base (⟨q.val,i q.property⟩ : U) ∈ D :=
    (Open.up_mem U (Y := pre f.base D) ⟨q.val,i q.property⟩).mp q.property
  refine ⟨Q,i,(Open.up_mem U p).mpr h,?_,?_⟩
  · intro q
    change f.base ((OpenPart.restrict i).base q) ∈ D
    rw [OpenPart.restrict_base]
    exact k q
  intro q
  exact (Open.up_mem V _).mp (l (k q))

end Direct
end Oka.Grauert.Forster
