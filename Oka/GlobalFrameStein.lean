module

public import Oka.GlobalFrameExtension

/-! Interpolation of bases by the sections of one direct image frame over a Stein base. -/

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
variable (hr : Coherent S (SheafOfModules.unit S))
variable (flat : ∀ x, RegularSequence.FlatOver u M d x)
variable (prev : ∀ y ∈ E, ∀ j, q = j+1 → TraceChange.Good u j y d M)

include a b hf hM hc hs r hr flat

include t prev in
theorem frame_prescribed [Fintype I]
    (v : ∀ y : E, Module.Basis I ℂ ↥(TraceBase.H u q c y.val d M)) :
    ∃ (x : I → (under M).H q) (U : Opens Y), E ⊆ U ∧
      Stable u q c d x U ∧ ∀ y : E, values u q c y.val d x = v y := by
  obtain ⟨x,hx⟩ := prescribed u q c d a b hf hM hs r t v
  obtain ⟨U,i,s⟩ := (stable_iff u q c d a b hf hM hc hr flat (x := x) (E := E)).mpr
    (fun y hy => ⟨(hx ⟨y,hy⟩).2,prev y hy⟩)
  exact ⟨x,U,i,s,fun y => (hx y).1⟩

theorem frame_iff (n : ℕ) :
    (∃ (x : Fin n → (under M).H q) (U : Opens Y), E ⊆ U ∧ Stable u q c d x U) ↔
      ∀ y ∈ E, TraceChange.Good u q y d M ∧ ClosedFibre.h u M c d q y = n ∧
        ∀ j, q = j+1 → TraceChange.Good u j y d M := by
  constructor
  · rintro ⟨x,U,i,s⟩ y hy
    obtain ⟨b,r⟩ := (stable_iff u q c d a b hf hM hc hr flat (x := x) (E := E)).mp
      ⟨U,i,s⟩ y hy
    obtain ⟨t,d'⟩ := (basis_iff u q c y d x).mp b
    exact ⟨good u q c y d x t,d'.trans (Fintype.card_fin n),r⟩
  intro h
  obtain ⟨x,hx⟩ := (finite_iff u q c d a b hf hM hc hs r n).mpr
    (fun y hy => ⟨(h y hy).1,(h y hy).2.1⟩)
  exact ⟨x,(stable_iff u q c d a b hf hM hc hr flat).mpr
    (fun y hy => ⟨hx y hy,(h y hy).2.2⟩)⟩
end Oka.Grauert.GlobalFrame
