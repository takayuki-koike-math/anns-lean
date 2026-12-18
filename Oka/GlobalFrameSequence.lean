module

public import Oka.GlobalFrameRank

/-! Interpolating bases of unbounded and varying ranks with one sequence of global classes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank FibreFrame RegularSequence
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
variable (hs : IsStein B) (r : Remmert.Isolated E)
variable (t : ∀ y ∈ E, TraceChange.Good u q y d M)

abbrev initial {K : Type} (x : ℕ → K) (n : ℕ) (i : Fin n) := x i.val

def Adapted (x : ℕ → (under M).H q) : Prop :=
  FibreFrame.IsBasis u q c p d (initial x (ClosedFibre.h u M c d q p)) ∧
    ∀ i, ClosedFibre.h u M c d q p ≤ i → FibreInterpolation.closed u q p d M (x i) = 0

include a b hf hM hs r t in
theorem any_rank (n : E → ℕ)
    (v : ∀ y : E, Module.Basis (Fin (n y)) ℂ ↥(TraceBase.H u q c y.val d M)) :
    ∃ x : ℕ → (under M).H q, ∀ y : E,
      values u q c y.val d (initial x (n y)) = v y ∧
      FibreFrame.IsBasis u q c y.val d (initial x (n y)) ∧
      ∀ i, n y ≤ i → FibreInterpolation.closed u q y.val d M (x i) = 0 := by
  let w := fun (y : E) (i : ℕ) => if h : i < n y then v y ⟨i,h⟩ else 0
  obtain ⟨x,hx⟩ := lift u q c d a b hf hM hs r t w
  refine ⟨x,fun y => ?_⟩
  have h : values u q c y.val d (initial x (n y)) = v y := by
    funext i
    exact (congrFun (hx y) i.val).trans (dite_eq_left i.isLt)
  exact ⟨h,of_basis u q c y.val d (v y) h,
    fun i hi => (congrFun (hx y) i).trans (dite_eq_right (not_lt.mpr hi))⟩

include a b hf hM hc hs r in
theorem sequence_iff :
    (∃ x : ℕ → (under M).H q, ∀ y ∈ E, Adapted u q c y d x) ↔
      ∀ y ∈ E, TraceChange.Good u q y d M := by
  constructor
  · rintro ⟨x,hx⟩ y hy
    exact good u q c y d _ ((basis_iff u q c y d _).mp (hx y hy).1).1
  intro t
  let n := fun y : E => ClosedFibre.h u M c d q y.val
  let v := fun y : E => (basis u q c y.val d a b hf hM hc (n := n y) rfl).some
  obtain ⟨x,hx⟩ := any_rank u q c d a b hf hM hs r t n v
  exact ⟨x,fun y hy => (hx ⟨y,hy⟩).2⟩
end Oka.Grauert.GlobalFrame
