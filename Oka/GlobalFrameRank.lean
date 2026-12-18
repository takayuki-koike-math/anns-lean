module

public import Oka.GlobalFrameLifting

/-! A single finite family of global cohomology classes on a discrete set of fixed fibre dimension. -/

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

omit [SecondCountableTopology Y] in
include a b hf hM hc in
theorem basis {n : ℕ} (h : ClosedFibre.h u M c d q p = n) :
    Nonempty (Module.Basis (Fin n) ℂ ↥(TraceBase.H u q c p d M)) := by
  let _ := Isolated.finite_closed u q c p d a b hf hM hc
  exact ⟨Module.finBasisOfFinrankEq ℂ _ h⟩

include a b hf hM hc hs r in
theorem finite_iff (n : ℕ) :
    (∃ x : Fin n → (under M).H q, ∀ y ∈ E, FibreFrame.IsBasis u q c y d x) ↔
      ∀ y ∈ E, TraceChange.Good u q y d M ∧ ClosedFibre.h u M c d q y = n := by
  constructor
  · rintro ⟨x,hx⟩ y hy
    obtain ⟨h,s⟩ := (basis_iff u q c y d x).mp (hx y hy)
    exact ⟨good u q c y d x h,s.trans (Fintype.card_fin n)⟩
  intro h
  have g := fun y hy => (h y hy).1
  let v := fun y : E => (basis u q c y.val d a b hf hM hc (h y.val y.property).2).some
  obtain ⟨x,hx⟩ := prescribed u q c d a b hf hM hs r g v
  exact ⟨x,fun y hy => (hx ⟨y,hy⟩).2⟩
end Oka.Grauert.GlobalFrame
