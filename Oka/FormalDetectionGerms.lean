module

public import Oka.FormalDetectionTest

/-! A specified formal generating system or basis at one point detects the same actual sections on a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)
variable (hj : P p ≠ ⊤)

open LocalRank Stein.Thickening

include c a b hf hM hj

theorem generates_iff :
    Function.Surjective (combine u q p d l x) ↔
      ∃ U : Opens Y, p ∈ U ∧ Generates (Parameter.image u M q) (FibreFrame.onOpen u q x U) := by
  rw [generating u q c p d l a b hf hM x hj,FrameDomain.matrix,onto_iff]
  constructor
  · intro t
    have g : LocalRank.generates c (Parameter.image u M q) p
        (germs c (FibreFrame.sections u q x) (show p ∈ (⊤ : Opens Y) from trivial)) := t
    obtain ⟨U,i,hp,hg⟩ := near_generates c (grauert_on_support u a b hf hM q).1
      (show p ∈ (⊤ : Opens Y) from trivial) g
    exact ⟨U,hp,hg⟩
  rintro ⟨U,hp,g⟩
  rw [← FibreFrame.germs_of_open u q c p x hp]
  exact germs_generate c g hp

theorem frame_iff :
    Function.Bijective (combine u q p d l x) ↔
      ∃ U : Opens Y, p ∈ U ∧ Frame (FibreFrame.onOpen u q x U) := by
  constructor
  · intro t
    obtain ⟨U,i,g⟩ := (generates_iff u q c p d l a b hf hM x hj).mp t.surjective
    have e := (basis u q c p d l a b hf hM x hj).mp t
    unfold FrameDomain.matrix at e
    rw [← FibreFrame.germs_of_open u q c p x i] at e
    obtain ⟨Z,k,hp,hf⟩ := independent_near c (grauert_on_support u a b hf hM q) g i e.injective
    exact ⟨Z,hp,by simpa only [FibreFrame.onOpen,rst_rst] using hf⟩
  rintro ⟨U,i,t⟩
  exact (basis u q c p d l a b hf hM x hj).mpr (FrameDomain.matrix_of_frame u q c p x i t)

theorem unique_expansion :
    (∀ w : threads u q p d M l,
      ∃! z : I → baseRing D p P, combine u q p d l x z = w) ↔
      ∃ U : Opens Y, p ∈ U ∧ Frame (FibreFrame.onOpen u q x U) := by
  rw [← frame_iff u q c p d l a b hf hM x hj]
  exact Function.bijective_iff_existsUnique _ |>.symm
end Oka.Grauert.FormalDetection
