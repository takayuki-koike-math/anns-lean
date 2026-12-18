module

public import Oka.TopTraceMixed

/-! The actual closed fibre group in top degree is the vector space of minimal generators of the higher direct image, with no flatness hypothesis. -/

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

include a b hf hM ht

theorem bijective :
    Function.Bijective (FlatFamily.beta u M c a b q p) :=
  LocalAdic.top_change u M q c p _ a b hf (LocalAdic.coordinates_closed D b p) le_rfl ht hM 1

def equiv :
    space D c (Parameter.image u M q) p ≃ₗ[ℂ] ↥(TraceBase.H u q c p d M) :=
  (LinearEquiv.ofBijective _ (bijective u q c p a b hf hM ht)).trans
    (TraceBase.closed u q c p d a b hf)

theorem equiv_project (x : source u.σ c p M q) :
    equiv u q c p d a b hf hM ht (project D c _ p x) =
      TraceChange.specialize u q p d M (SupportTrace.equiv u.σ c p M hf q x) :=
  TraceBase.closed_beta u q c p d a b hf x

theorem dimension :
    ClosedFibre.h u M c d q p = size D c (Parameter.image u M q) p :=
  (equiv u q c p d a b hf hM ht).finrank_eq.symm

include c in
theorem good : TraceChange.Good u q p d M :=
  (TraceBase.good u q c p d a b hf).mp (bijective u q c p a b hf hM ht).surjective

include c in
theorem reduction :
    TraceChange.Reduces u.σ p q (StalkRing.maximal D p) (toClosed u d {p} M) :=
  (TraceBase.reduction u q c p d a b hf).mp (bijective u q c p a b hf hM ht)
end Oka.Grauert.TopFibre
