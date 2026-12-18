module

public import Oka.TopFibreSupport
public import Oka.TopFibreVariation

/-! Pointed infinitesimal fibre groups with the actual quotient sheaves, identified in all degrees and at every order with the local equation model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank CohomologicalDimension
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
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

abbrev group (M : SheafOfModules.{0} R) (n : ℕ) :=
  TraceBase.fibre u q c p (TraceTower.piece u d (TraceFormal.pointIdeal D p) M n)

def length (M : SheafOfModules.{0} R) (n : ℕ) :=
  Module.finrank ℂ (group u q c p d M n)

def identify (n : ℕ) :
    ↥(LocalAdic.pointLevel u M q c p b n) ≃ₗ[ℂ] ↥(group u q c p d M n) :=
  TraceBase.identify u q c p d a b hf (TraceFormal.point_local D b p) (along_point p D)
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p)
    (zeros_along D isClosed_singleton).le n

omit [SecondCountableTopology Y] [LocallyCompactSpace Y] [SecondCountableTopology X]
  [LocallyCompactSpace X] in
theorem evaluate (n : ℕ) (x : source u.σ c p M q) :
    identify u q c p d a b hf n (LocalAdic.toLevel u M q c p a b n x) =
      TraceTower.send u q p d (TraceFormal.pointIdeal D p) M n
        (SupportTrace.equiv u.σ c p M hf q x) :=
  TraceBase.identify_specialize u q c p d a b hf (TraceFormal.point_local D b p)
    (along_point p D) (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p)
    (zeros_along D isClosed_singleton).le n x

include a b hf
omit [SecondCountableTopology Y] [LocallyCompactSpace Y] [SecondCountableTopology X]
  [LocallyCompactSpace X] in
theorem length_eq (n : ℕ) :
    length u q c p d M n = number u M q c b n p :=
  (identify u q c p d a b hf n).finrank_eq.symm

omit [SecondCountableTopology Y] [LocallyCompactSpace Y] [SecondCountableTopology X]
  [LocallyCompactSpace X] in
theorem closed_eq :
    ClosedFibre.h u M c d q = first u M q c b :=
  funext fun y => TraceBase.dimension u q c y d a b hf
end Oka.Grauert.TopFibre
