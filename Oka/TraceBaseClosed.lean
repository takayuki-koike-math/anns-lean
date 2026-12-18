module

public import Oka.TraceBaseFirst

/-! Cohomology of the closed fibre, using the inverse image of the actual quotient of the original coefficient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

/-- This uses only the quotient sheaf and the underlying topological fibre. -/
abbrev H (M : SheafOfModules.{0} R) :=
  fibre u q c p (closedCoefficients u d {p} M)

def h (M : SheafOfModules.{0} R) : ℕ := Module.finrank ℂ (H u q c p d M)

def closed :
    ↥(FlatFamily.H u M c b q p) ≃ₗ[ℂ] ↥(H u q c p d M) :=
  first u q c p d a b hf (TraceFormal.point_local D b p) (along_point p D)
    (coordinates D b p) (coordinates_closed D b p) (zeros_along D isClosed_singleton).le

theorem closed_beta (x : Adic.E u q c p M) :
    closed u q c p d a b hf (FlatFamily.beta u M c a b q p (Submodule.Quotient.mk x)) =
      rightMap f p (toClosed u d {p} M) q (SupportTrace.equiv u.σ c p M hf q x) :=
  first_change u q c p d a b hf (TraceFormal.point_local D b p) (along_point p D)
    (coordinates D b p) (coordinates_closed D b p) (zeros_along D isClosed_singleton).le x

include a hf in
theorem dimension : h u q c p d M = FlatFamily.h u M c b q p :=
  (closed u q c p d a b hf).finrank_eq.symm
end Oka.Grauert.TraceBase
