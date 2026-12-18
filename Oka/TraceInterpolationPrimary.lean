module

public import Oka.TraceInterpolationModulus

/-! Arbitrary finite orders and arbitrary primary ideals on a closed discrete set. One global cohomology class realizes the prescribed finite portions of all compatible fibre families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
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

include c a b hs hf hM r hA

theorem primary (v : ∀ y : E, H u.σ y.val M q) :
    ∃ x : (under M).H q, ∀ y : E,
      (show H u.σ y.val M q from value f q y.val M x) - v y ∈ multiples u q y.val M (A' y) (n y) := by
  let w (y : E) := (SupportTrace.equiv u.σ c y.val M hf q).symm (v y)
  obtain ⟨s,ht⟩ := JetInterpolation.primary D c r b
    (grauert_on_support u a b hf hM q) hs (fun y => A' y y.val) hA n w
  obtain ⟨x,hx⟩ := (LerayBoundary.bijective u.σ q
    (Leray.bijective q u a b hs hf hM)).surjective s
  exact ⟨x,fun y => modulus_sub u q c y.val hf (P := A' y) (v := v y) (ht y) hx⟩

include lA

theorem simultaneous (v : ∀ y : E, H u.σ y.val M q) :
    ∃ x : (under M).H q, ∀ y : E, ∀ i ≤ n y,
      jet u q y.val d (A' y) M i x = send u q y.val d (A' y) M i (v y) := by
  obtain ⟨x,hx⟩ := primary u q c a b hs hf hM r A' hA n v
  refine ⟨x,fun y i hi => ?_⟩
  rw [← jet_down u q y.val d (lA y) hi,← send_down u q y.val d (lA y) hi (v y)]
  exact congrArg _ (jet_eq u q y.val d (lA y) (hx y))

theorem threads_at (t : ∀ y : E, threads u q y.val d M (lA y)) :
    ∃ x : (under M).H q, ∀ y : E, ∀ i ≤ n y,
      jet u q y.val d (A' y) M i x = ev u q y.val d M (lA y) i (t y) := by
  choose v hv using fun y : E =>
    TraceFormal.approximate u q c y.val d a b hf hM (lA y) (t y) (n y)
  obtain ⟨x,hx⟩ := simultaneous u q c d a b hs hf hM r A' hA lA n v
  exact ⟨x,fun y i e => (hx y i e).trans (hv y i e)⟩
end Oka.Grauert.TraceInterpolation
