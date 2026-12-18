module

public import Oka.TraceStabilityLifting

/-! The kernels and cokernels of the individual comparison maps form pro-zero systems, with one bound for all degrees. -/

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

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem compare_range (M : SheafOfModules.{0} R) (n : ℕ) :
    LinearMap.range (TraceTower.compare u q p d M l n) =
      LinearMap.range (send u q p d P M n) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨x,rfl⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨Submodule.Quotient.mk v,rfl⟩

include c a b hf hM
theorem pro_zero (n : ℕ) :
    let _ := StalkRing.ring D p
    ∃ j : ℕ, ∃ h : n ≤ j, ∀ m, ∀ r : j ≤ m, ∀ q : ℕ,
      (∀ y ∈ LinearMap.ker (TraceTower.compare u q p d M l m),
        AdicCompletion.transitionMap (P p) (H u.σ p M q) (h.trans r) y = 0) ∧
      (∀ x, down u q p d M l (h.trans r) x ∈ LinearMap.range (TraceTower.compare u q p d M l n)) := by
  let _ := StalkRing.ring D p
  obtain ⟨j,h,t⟩ := estimates u c p d a b hf hM l n
  refine ⟨j,h,fun m r q => ?_⟩
  constructor
  · intro y hy
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero (multiples u q p M P n)).mpr
      ((t m r q).1 (show v ∈ LinearMap.ker (send u q p d P M m) from hy))
  · intro x
    rw [compare_range,← (t m r q).2]
    exact ⟨x,rfl⟩
end Oka.Grauert.TraceStability
