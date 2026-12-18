module

public import Oka.FrameDomainMaximal

/-! Numerical detection of the same frame without flatness in top degree. -/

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
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

open CohomologicalDimension

variable (M) in
def Growth : Prop :=
  ∀ n, TopFibre.length u q c p d M n =
    ClosedFibre.h u M c d q p * LocalRank.ringLength D c p n

include a b hf hM hc

theorem top_spans (e : relative M p a hf ≤ q) :
    FibreFrame.Spans u q c p d x ↔ Function.Surjective (matrix u q c p x) :=
  (FibreFrame.spans_iff u q c p d a b hf
    (TopFibre.bijective u q c p a b hf hM ((relative_le u M q p a b hf).mp e)) hM hc x).trans
      (onto_iff c _ p _).symm

theorem top_valid (e : relative M p a hf ≤ q) :
    Function.Bijective (matrix u q c p x) ↔
      FibreFrame.IsBasis u q c p d x ∧ Growth u M q c p d := by
  constructor
  · intro h
    have w := TopFibre.bijective u q c p a b hf hM ((relative_le u M q p a b hf).mp e)
    have sp := (top_spans u q c p d a b hf hM hc x e).mpr h.surjective
    have je := FibreFrame.near_frame u q c p d a b hf w hM x sp
      (near_of_basis c _ p _ (grauert_on_support u a b hf hM q) h)
    obtain ⟨U,i,t⟩ := je
    have s := FibreFrame.basis_of_frame u q c p d a b hf w hM hc x i t
    exact ⟨s,(FibreFrame.top_frame u q c p d a b hf hM hc x s e).mp ⟨U,i,t⟩⟩
  rintro ⟨s,t⟩
  obtain ⟨U,i,f⟩ := (FibreFrame.top_frame u q c p d a b hf hM hc x s e).mpr t
  exact matrix_of_frame u q c p x i f

include bound

theorem top_nonspanning :
    AnalyticSubset B {y | ¬ FibreFrame.Spans u q c y d x} := by
  simp only [top_spans u q c _ d a b hf hM hc x (bound _)]
  exact missing_analytic u q c a b hf hM x

include hr in
theorem top_obstruction :
    AnalyticSubset B {y | ¬ (FibreFrame.IsBasis u q c y d x ∧ Growth u M q c y d)} := by
  simp only [← top_valid u q c _ d a b hf hM hc x (bound _)]
  exact fails_analytic u q c a b hf hM hr x
end Oka.Grauert.FrameDomain
