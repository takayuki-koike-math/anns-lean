module

public import Oka.TraceContinuityCoordinates

/-! The extensions into the finite-level terms automatically commute with the transition maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}
variable (t : Local Q)
variable (j : Refines D p P Q)
variable (v : H u.σ p M q →ₗ[StalkRing.stalk S p] threads u r p d N t)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include j t in
theorem killed (N : SheafOfModules.{0} R) (n : ℕ) :
    ∃ m : ℕ, power D P m p ≤ Module.annihilator (StalkRing.stalk S p) (level u q p d Q N n) := by
  obtain ⟨m,hm⟩ := j n
  exact ⟨m,hm.trans (annihilator u q p d t N n)⟩

def component (n : ℕ) : threads u q p d M l →ₗ[StalkRing.stalk S p] level u r p d Q N n :=
  fromClasses u q c p d a b hf hM l ((ev u r p d N t n).comp v)
    (killed u r p d t j N n)

theorem component_into (n : ℕ) (x : H u.σ p M q) :
    component u q c p d a b hf hM l t j v n (into u q p d M l x) = ev u r p d N t n (v x) :=
  fromClasses_into u q c p d a b hf hM l ((ev u r p d N t n).comp v)
    (killed u r p d t j N n) x

theorem commute {n m : ℕ} (e : n ≤ m) :
    (down u r p d N t e).comp (component u q c p d a b hf hM l t j v m) =
      component u q c p d a b hf hM l t j v n := by
  obtain ⟨s,hs⟩ := killed u r p d t j N n
  apply determined u q c p d a b hf hM l s hs
  intro x
  rw [LinearMap.comp_apply,component_into,component_into,TraceTower.compatible]
end Oka.Grauert.TraceContinuity
