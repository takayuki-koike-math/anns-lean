module

public import Oka.JointGenericFreeness

/-! Lengths and a cofinal flatness criterion using ordinary cohomology of the thickened fibres in top degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank LocalAdic
variable (hc : (D.map ⊤).comp c = b.scalars)


def number (n : ℕ) (y : Y) : ℕ := Module.finrank ℂ (pointLevel u M q c y b n)

abbrev first := number u M q c b 1

include a b hf hM
variable (hd : relative M p a hf ≤ q)
include hd

theorem formula (n : ℕ) :
    number u M q c b n p = lengthAt D c (Parameter.image u M q) p n :=
  (LinearEquiv.ofBijective _ (LocalAdic.top_base_change u M q c p a b hf hM hd n)).finrank_eq.symm

theorem first_eq :
    first u M q c b p = size D c (Parameter.image u M q) p :=
  formula u M q c p a b hf hM hd 1

include hc

theorem nonzero : first u M q c b p ≠ 0 ↔ p ∈ moduleSupport (Parameter.image u M q) := by
  rw [first_eq u M q c p a b hf hM hd,Ne,
    LocalRank.size_zero D c _ p b hc (grauert_on_support u a b hf hM q).1,not_not]

theorem estimate (n : ℕ) :
    number u M q c b n p ≤ first u M q c b p * ringLength D c p n := by
  rw [formula u M q c p a b hf hM hd,first_eq u M q c p a b hf hM hd]
  exact length_bound D c _ p b hc (grauert_on_support u a b hf hM q).1 n

theorem equality (r : ℕ) (h : FreeNear (Parameter.image u M q) p r) (n : ℕ) :
    number u M q c b n p = r * ringLength D c p n := by
  rw [formula u M q c p a b hf hM hd]
  exact length_eq D c _ p b hc h n

theorem cofinal :
    FreeNear (Parameter.image u M q) p (first u M q c b p) ↔
      ∀ k : ℕ, ∃ n ≥ k, number u M q c b n p = first u M q c b p * ringLength D c p n := by
  simp only [first_eq u M q c p a b hf hM hd,formula u M q c p a b hf hM hd]
  exact free_iff_length D c _ p b hc (grauert_on_support u a b hf hM q)

theorem flat_iff :
    FlatAt D c (Parameter.image u M q) p ↔
      ∀ n, number u M q c b n p = first u M q c b p * ringLength D c p n := by
  simp only [first_eq u M q c p a b hf hM hd,formula u M q c p a b hf hM hd]
  exact flat_iff_length D c _ p b hc (grauert_on_support u a b hf hM q)

end Oka.Grauert.TopFibre
