module

public import Oka.AnalyticFiltrationRealize
public import Oka.AnalyticFiltrationEquivalent
public import Oka.SmoothLocusSingular

/-! Regular analytic strata realizing any generic property and any constructible values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

theorem general_regular (X : AnalyticSpace) :
    General X (fun Z _ z => IsRegularLocalRing (Z.LocalRing z)) := by
  intro Z _ _ t
  refine ⟨_,SmoothLocus.analytic Z,?_,fun _ h => not_not.mp h⟩
  rw [SmoothLocus.reduced_reg t]
  exact Normalize.dense_reg Z.atlas

def Stratum.Regular (A : Stratum X E L) : Prop :=
  ∀ z : A.space, IsRegularLocalRing (A.space.LocalRing z)

theorem Stratum.regular_iff (A : Stratum X E L) :
    A.Regular ↔ ∀ z ∈ A.domain, IsRegularLocalRing (A.ambient.LocalRing z) :=
  ⟨fun h z t => (SmoothLocus.open_iff (OpenPart.immersion A.domain) ⟨z,t⟩).mp (h ⟨z,t⟩),
    fun h z => (SmoothLocus.open_iff (OpenPart.immersion A.domain) z).mpr (h _ z.property)⟩

theorem General.smooth_adapt (s : General X R) (v : Stratified X H) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)),
      P.Adapted H ∧ (∀ n, (A n).Regular) ∧
      ∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z := by
  obtain ⟨P,A,t,k⟩ := (s.and (general_regular X)).adapt v
  exact ⟨P,A,t,fun n => (A n).regular_iff.mpr (fun z l => (k n z l).2),
    fun n z l => (k n z l).1⟩

theorem regular_criterion :
    Stratified X H ↔
      ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)),
        (∀ n, (A n).Regular) ∧ ∀ n, IsLocallyConstant (fun x : P.layer n => H x.val) := by
  constructor
  · intro v
    obtain ⟨P,A,t,k⟩ := (general_regular X).adapt v
    exact ⟨P,A,fun n => (A n).regular_iff.mpr (k n),t.locally_constant⟩
  rintro ⟨P,_,_,e⟩
  exact criterion.mpr ⟨P,e⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
