module

public import Oka.GlobalFrameStein

/-! The optimal number of global cohomology classes needed for fibrewise generation on a closed discrete set. -/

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

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem spans_initial (x : ℕ → (under M).H q) {m n : ℕ} (le : m ≤ n)
    (s : FibreFrame.Spans u q c p d (initial x m)) : FibreFrame.Spans u q c p d (initial x n) := by
  unfold FibreFrame.Spans FibreFrame.evaluate at *
  rw [← LinearMap.range_eq_top,Fintype.range_linearCombination] at s ⊢
  apply top_unique
  rw [← s]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE le i,rfl⟩

include a b hf hM hc hs r in
theorem bounded_iff (n : ℕ) :
    (∃ x : Fin n → (under M).H q, ∀ y ∈ E, FibreFrame.Spans u q c y d x) ↔
      ∀ y ∈ E, TraceChange.Good u q y d M ∧ ClosedFibre.h u M c d q y ≤ n := by
  constructor
  · rintro ⟨x,hx⟩ y hy
    have s := hx y hy
    have f := LinearMap.finrank_le_finrank_of_surjective
      (show Function.Surjective (FibreFrame.evaluate u q c y d x) from s)
    exact ⟨good u q c y d x s,f.trans_eq ((Module.finrank_pi ℂ).trans (Fintype.card_fin n))⟩
  intro h
  obtain ⟨x,hx⟩ := (sequence_iff u q c d a b hf hM hc hs r).mpr (fun y hy => (h y hy).1)
  refine ⟨initial x n,fun y hy => ?_⟩
  exact spans_initial u q c y d x (h y hy).2 ((basis_iff u q c y d _).mp (hx y hy).1).1
end Oka.Grauert.GlobalFrame
