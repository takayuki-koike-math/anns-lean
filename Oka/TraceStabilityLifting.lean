module

public import Oka.TraceStabilityUniform

/-! A uniform finite extension test for the existence of compatible extensions to every order. -/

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

include c a b hf hM

theorem lift_iff (n : ℕ) :
    ∃ j : ℕ, ∃ h : n ≤ j, ∀ q : ℕ, ∀ x : level u q p d P M n,
      (∃ y, down u q p d M l h y = x) ↔
        ∃ z : threads u q p d M l, ev u q p d M l n z = x := by
  obtain ⟨j,h,t⟩ := stable u c p d a b hf hM l n
  refine ⟨j,h,fun q x => ?_⟩
  exact Iff.of_eq (congrArg (fun V => x ∈ V) (t j le_rfl q))

theorem extendible (n : ℕ) (x : level u q p d P M n) :
    (∀ m, ∀ h : n ≤ m, ∃ y, down u q p d M l h y = x) ↔
      ∃ v, send u q p d P M n v = x := by
  obtain ⟨j,h,t⟩ := estimates u c p d a b hf hM l n
  constructor
  · intro s
    have a : x ∈ LinearMap.range (down u q p d M l h) := s j h
    rw [(t j le_rfl q).2] at a
    exact a
  rintro ⟨v,rfl⟩ m r
  exact ⟨_,send_down u q p d l r v⟩

theorem onto_iff (n : ℕ) :
    ∃ j : ℕ, ∃ h : n ≤ j, ∀ q : ℕ,
      Function.Surjective (down u q p d M l h) ↔
        Function.Surjective (send u q p d P M n) := by
  obtain ⟨j,h,t⟩ := estimates u c p d a b hf hM l n
  refine ⟨j,h,fun q => ?_⟩
  rw [← LinearMap.range_eq_top,← LinearMap.range_eq_top,(t j le_rfl q).2]
end Oka.Grauert.TraceStability
