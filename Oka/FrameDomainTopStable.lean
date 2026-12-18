module

public import Oka.FrameDomainTop

/-! The largest stable open set in top degree, without a flatness hypothesis. -/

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
include a b hf hM hc

theorem top_stable (h : ∀ y ∈ V, relative M y a hf ≤ q) :
    GlobalFrame.Stable u q c d x V ↔
      ∀ y ∈ V, FibreFrame.IsBasis u q c y d x ∧ Growth u M q c y d := by
  constructor
  · intro e y hy
    exact (top_valid u q c y d a b hf hM hc x (h y hy)).mp (matrix_of_frame u q c y x hy e.1)
  intro e
  refine ⟨GlobalFrame.frame_of_local u q c x ?_,fun y hy => ⟨(e y hy).1,fun P l => ?_⟩⟩
  · intro y hy
    exact (FibreFrame.top_frame u q c y d a b hf hM hc x (e y hy).1 (h y hy)).mpr (e y hy).2
  · exact TopTrace.change u q c y d a b hf hM l ((relative_le u M q y a b hf).mp (h y hy))

include bound hr

def topDomain : Opens Y :=
  ⟨{y | FibreFrame.IsBasis u q c y d x ∧ Growth u M q c y d},
    isClosed_compl_iff.mp (top_obstruction u q c d a b hf hM hc hr x bound).closed⟩

theorem top_largest :
    GlobalFrame.Stable u q c d x V ↔ V ≤ topDomain u q c d a b hf hM hc hr x bound :=
  (top_stable u q c d a b hf hM hc x (V := V) (fun y _ => bound y)).trans
    ⟨fun h _ hy => h _ hy,fun h _ hy => h hy⟩

theorem top_complement :
    AnalyticSubset B (topDomain u q c d a b hf hM hc hr x bound : Set Y)ᶜ :=
  top_obstruction u q c d a b hf hM hc hr x bound
end Oka.Grauert.FrameDomain
