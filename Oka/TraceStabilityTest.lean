module

public import Oka.TraceStabilityPoint

/-! For a family flat at the given fibre one finite tower test detects base change for all ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceStability
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)

variable (hr : Coherent S (SheafOfModules.unit S)) (k : RegularSequence.FlatAlong u M p d)
include c a b hf hM hr k

theorem all_ideals :
    ∃ j : ℕ, ∃ h : 1 ≤ j, ∀ m, ∀ r : j ≤ m, ∀ q : ℕ,
      Function.Surjective (down u q p d M (TraceFormal.point_local D b p) (h.trans r)) ↔
        ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  obtain ⟨j,h,t⟩ := point_test u c p d a b hf hM
  exact ⟨j,h,fun m r q => (t m r q).trans (TraceIdeal.test u q c p d a b hf hM hr k)⟩

theorem higher_free :
    ∃ j : ℕ, ∃ h : 1 ≤ j, ∀ m, ∀ r : j ≤ m,
      (∀ q, Function.Surjective
        (down u q p d M (TraceFormal.point_local D b p) (h.trans r))) ↔
        p ∉ ImageRank.singular u M := by
  obtain ⟨j,h,t⟩ := point_test u c p d a b hf hM
  refine ⟨j,h,fun m r => ?_⟩
  rw [TraceChange.simultaneous u c p d a b hf hM hr k]
  exact forall_congr' (t m r)
end Oka.Grauert.TraceStability
