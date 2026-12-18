module

public import Oka.TraceTensorPoint
public import Oka.TraceChangeUniversal

/-! Finite-length tensor coefficients commute with trace cohomology when residue specialization is onto. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily Stein.Open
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable (k : FlatAlong u M p d) (h : TraceChange.Good u q p d M)
variable {K : ModuleCat.{0} (StalkRing.stalk S p)} {W' : AbSheaf (Fiber f p)}
variable (v' : K → (trace f p M ⟶ W'))
open TraceFormal TraceTower
open scoped TensorProduct

/-- The condition only concerns the stalks of the coefficient sheaves. -/
def Represents : Prop :=
  let _ := StalkRing.ring D p
  ∀ x : Fiber f p, FibreTensor.Realizes (atPoint u.σ p D d M x) v'

include a b c hf hM hr k h

theorem power_cohomology (n : ℕ) :
    let _ := StalkRing.ring D p
    FibreTensor.QuotientAt (action u.σ p D d M q).coh (StalkRing.maximal D p ^ n)
      (traceMap f p (π u d (pointIdeal D p) M n)) := by
  let _ := StalkRing.ring D p
  have e := (TraceChange.universal u q c p d a b hf hM hr k).mp h _
    ((point_local D b p).pow D n)
  have l : IdealFamily.power D (pointIdeal D p) n p = StalkRing.maximal D p ^ n := by
    change Components.along D {p} p ^ n = _
    rw [along_point]
  rw [l] at e
  exact on_cohomology u q p d _ e

theorem finite_length (j : IsFiniteLength (StalkRing.stalk S p) K)
    (t : Represents u p d v') :
    let _ := StalkRing.ring D p
    ∃ e : (K ⊗[StalkRing.stalk S p] H u.σ p M q) ≃+ W'.H q,
      ∀ y z, e (y ⊗ₜ[StalkRing.stalk S p] z) = Sheaf.H.map (v' y) q z := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := StalkRing.noetherian D b p
  have e := at_maximal u q p d b M
  rw [StalkRing.maximal_eq D b p] at e
  refine FibreTensor.of_powers (flat u q p d k) e h ?_ j t
  intro n
  rw [← StalkRing.maximal_eq D b p]
  exact ⟨_,_,at_power u q p d b M n,power_cohomology u q c p d a b hf hM hr k h n⟩
end Oka.Grauert.TraceTensor
