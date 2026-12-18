module

public import Oka.RegularFree
public import Oka.RegularAction
public import Oka.FlatLengthCriterion

/-! Regular systems of parameters and finite modules over analytic local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l : List (Coeff S ⊤)}

def Spans (l : List (Coeff S ⊤)) : Prop :=
  let _ := StalkRing.ring D p
  Ideal.ofList (l.map (global S p)) = maximal D p

theorem vanishes (e : Spans D p l) : Vanishes D l p := by
  let _ := StalkRing.ring D p
  intro z hz
  rw [← eval_global,← mem_maximal,← show Ideal.ofList (l.map (global S p)) = _ from e]
  exact Ideal.subset_span (List.mem_map_of_mem hz)

variable (b : Atlas B)
include b

theorem free_at (hL : L.IsFiniteType) (e : Spans D p l)
    (h : Weak D c p L l) : LocalRank.FreeAt c L p := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := structureAt c L p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c L p hL
  exact free_of_weak (M := G c L p) (l := l.map (global S p)) h
    (Eq.trans e (maximal_eq D b p))

theorem free_near (hL : Coherent S L) (e : Spans D p l) (r : BaseRegular D p l) :
    Weak D c p L l ↔ ∃ n, LocalRank.FreeNear L p n :=
  ⟨fun h => (LocalRank.free_iff D c L p hL).mp (free_at D c p b hL.1 e h),
    fun h => flat_weak D c p r ((LocalRank.flat_iff D c L p b hL).mpr h)⟩
end Oka.Grauert.RegularSequence
