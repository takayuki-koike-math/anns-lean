module

public import Oka.FrameDomainTopStable

/-! Exact criterion for realising one stable frame around a discrete set in top degree. -/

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
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

open CohomologicalDimension

variable (hs : IsStein B) (r : Remmert.Isolated E)

include a b hf hM hc hr bound hs r

theorem top_interpolation (n : ℕ) :
    (∃ (z : Fin n → (under M).H q) (U : Opens Y), E ⊆ U ∧ GlobalFrame.Stable u q c d z U) ↔
      ∀ y ∈ E, ClosedFibre.h u M c d q y = n ∧ Growth u M q c y d := by
  constructor
  · rintro ⟨z,U,i,h⟩ y hy
    obtain ⟨s,g⟩ := (top_stable u q c d a b hf hM hc z
      (V := U) (fun y _ => bound y)).mp h y (i hy)
    exact ⟨((FibreFrame.basis_iff u q c y d z).mp s).2.trans (Fintype.card_fin n),g⟩
  intro h
  have t (y : Y) (_ : y ∈ E) : TraceChange.Good u q y d M :=
    TopFibre.good u q c y d a b hf hM ((relative_le u M q y a b hf).mp (bound y))
  obtain ⟨z,hz⟩ := (GlobalFrame.finite_iff u q c d a b hf hM hc hs r n).mpr
    (fun y hy => ⟨t y hy,(h y hy).1⟩)
  exact ⟨z,topDomain u q c d a b hf hM hc hr z bound,
    fun y hy => ⟨hz y hy,(h y hy).2⟩,
    (top_largest u q c d a b hf hM hc hr z bound).mpr le_rfl⟩
end Oka.Grauert.FrameDomain
