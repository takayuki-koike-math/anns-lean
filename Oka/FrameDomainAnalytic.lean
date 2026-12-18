module

public import Oka.FrameDomainStalk

/-! Analytic complements of the generation domain and the domain of a specified stable basis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FrameDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M)
variable {I : Type}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S))
variable [Fintype I] (x : I → (under M).H q)
variable (flat : ∀ x, RegularSequence.FlatOver u M d x)

include a b hf hM hc hr flat

theorem nonspanning :
    AnalyticSubset B {y | ¬ FibreFrame.Spans u q c y d x} := by
  have g := TraceChange.failure u q c d a b hf hM hr hc flat
  have s := missing_analytic u q c a b hf hM x
  apply analytic_iff_equations.mpr
  intro y
  apply ((analytic_iff_equations.mp g y).union (analytic_iff_equations.mp s y)).congr
  filter_upwards with z
  simp only [Set.mem_ofPred_eq,Set.mem_union,
    spans u q c z d a b hf hM hc hr x (fun i _ => flat i)]
  tauto

theorem obstruction :
    AnalyticSubset B {y | ¬ Valid u q c y d x} := by
  have g := TraceChange.failure u q c d a b hf hM hr hc flat
  have s := fails_analytic u q c a b hf hM hr x
  apply analytic_iff_equations.mpr
  intro y
  apply ((analytic_iff_equations.mp g y).union (analytic_iff_equations.mp s y)).congr
  filter_upwards with z
  simp only [Set.mem_ofPred_eq,Set.mem_union,
    valid u q c z d a b hf hM hc hr x (fun i _ => flat i)]
  tauto

theorem open_valid : IsOpen {y | Valid u q c y d x} :=
  isClosed_compl_iff.mp (obstruction u q c d a b hf hM hc hr x flat).closed

def domain : Opens Y :=
  ⟨{y | Valid u q c y d x},open_valid u q c d a b hf hM hc hr x flat⟩
end Oka.Grauert.FrameDomain
