module

public import Oka.FibreInterpolationImage

/-! The actual complex-linear restriction to the closed fibre agrees with the base change map. Its global surjectivity test uses no flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower RegularSequence TraceInterpolation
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
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)
variable (hr : Coherent S (SheafOfModules.unit S)) (k : ∀ y ∈ E, FlatAlong u M y d)

def linear (M : SheafOfModules.{0} R) :
    let _ := Serre.complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] ↥(TraceBase.H u q c p d M) := by
  let _ := Serre.complexModule ((pull u.σ ⊤).comp c) M q
  let _ := Serre.complexModule ((pull u.σ ⊤).comp c) (closedCoefficients u d {p} M) q
  let _ := TraceGerm.complex u.σ c p (closedCoefficients u d {p} M) q
  exact (TraceRestriction.linear u.σ c p (closedCoefficients u d {p} M) q).comp
    (Serre.linearMap ((pull u.σ ⊤).comp c) q (toClosed u d {p} M))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem linear_apply (x : (under M).H q) :
    linear u q c p d M x = closed u q p d M x :=
  (closed_apply u q p d x).symm

omit [LocallyCompactSpace X] [SecondCountableTopology X] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] in
theorem beta (x : (under M).H q) :
    TraceBase.closed u q c p d a b hf
      (FlatFamily.beta u M c a b q p
        (Submodule.Quotient.mk (TraceRestriction.atPoint u.σ c p M q x))) =
      closed u q p d M x := by
  rw [TraceBase.closed_beta,TraceRestriction.comparison]
  rfl

include hs hf hM r in
theorem onto_beta :
    Function.Surjective (family u q d M E) ↔
      ∀ y ∈ E, Function.Surjective (FlatFamily.beta u M c a b q y) := by
  rw [onto u q c d a b hs hf hM r]
  exact forall_congr' fun y => forall_congr' fun _ => (TraceBase.good u q c y d a b hf).symm
end Oka.Grauert.FibreInterpolation
