module

public import Oka.GlobalFrameGluing

/-! One neighbourhood of an arbitrary subset and compatibility with all coherent quotient base changes. -/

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

variable [Fintype I]

def Stable (x : I → (under M).H q) (V : Opens Y) : Prop :=
  LocalRank.Frame (FibreFrame.onOpen u q x V) ∧
    ∀ y ∈ V, FibreFrame.IsBasis u q c y d x ∧
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q y d M l)

include a b hf hM hc hr

theorem extends_iff {x : I → (under M).H q}
    (k : ∀ y ∈ E, FlatAlong u M y d)
    (h : ∀ y ∈ E, FibreFrame.IsBasis u q c y d x) :
    (∃ U : Opens Y, E ⊆ U ∧ LocalRank.Frame (FibreFrame.onOpen u q x U)) ↔
      ∀ y ∈ E, ∀ j, q = j+1 → TraceChange.Good u j y d M := by
  constructor
  · rintro ⟨U,i,fr⟩ y hy
    exact (adjacent u q c y d a b hf hM hc hr (k y hy) x (h y hy)).mp ⟨U,i hy,fr⟩
  intro r
  have w (y : Y) (hy : y ∈ E) := (adjacent u q c y d a b hf hM hc hr
    (k y hy) x (h y hy)).mpr (r y hy)
  obtain ⟨U,i,fr,_⟩ := unite u q c x (E := E) (Z := fun _ => True) (by
    intro y hy
    obtain ⟨U,hu,hf⟩ := w y hy
    exact ⟨U,hu,hf,fun _ _ => trivial⟩)
  exact ⟨U,i,fr⟩

include flat in
theorem stable_iff {x : I → (under M).H q} :
    (∃ U : Opens Y, E ⊆ U ∧ Stable u q c d x U) ↔
      ∀ y ∈ E, FibreFrame.IsBasis u q c y d x ∧
        ∀ j, q = j+1 → TraceChange.Good u j y d M := by
  constructor
  · rintro ⟨U,i,fr,h⟩ y hy
    have e := (h y (i hy)).1
    exact ⟨e,(adjacent u q c y d a b hf hM hc hr (fun z _ => flat z) x e).mp ⟨U,i hy,fr⟩⟩
  intro h
  exact unite u q c x (E := E)
    (Z := fun y => FibreFrame.IsBasis u q c y d x ∧
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q y d M l))
    (fun y hy => persist_basis u q c y d a b hf hM hc hr x flat (h y hy).1 (h y hy).2)
end Oka.Grauert.GlobalFrame
