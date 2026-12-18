module

public import Oka.TraceStabilityTest
public import Oka.FormalComparisonMiddle

/-! Finite modules of fibre classes; linear maps of arbitrary cohomological degree act on their adic completions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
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

include c a b hf hM in
theorem finite : Module.Finite (StalkRing.stalk S p) (H u.σ p M q) :=
  TraceFamily.finite u q c p a b hf hM

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable {q}
def complete (P : Ideals S)
    (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r) :
    completion u q p M P →ₗ[StalkRing.stalk S p] completion u r p N P :=
  let _ := StalkRing.ring D p
  (AdicCompletion.map (P p) v).restrictScalars (StalkRing.stalk S p)

theorem complete_of (P : Ideals S)
    (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r) (x : H u.σ p M q) :
    complete u p P v (TraceTower.of u q p M P x) = TraceTower.of u r p N P (v x) :=
  let _ := StalkRing.ring D p
  AdicCompletion.map_of (P p) v x

theorem complete_comp (P : Ideals S)
    (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r)
    (w : H u.σ p N r →ₗ[StalkRing.stalk S p] H u.σ p F s)
    (x : completion u q p M P) :
    complete u p P w (complete u p P v x) = complete u p P (w.comp v) x :=
  let _ := StalkRing.ring D p
  AdicCompletion.map_comp_apply (P p) v w x
end Oka.Grauert.TraceLong
