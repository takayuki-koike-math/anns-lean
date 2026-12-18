module

public import Oka.FrameDomainEquations

/-! Simultaneous tests at the stalk for generation and stable frames. -/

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

def Valid : Prop :=
  FibreFrame.IsBasis u q c p d x ∧ ∀ j, q = j+1 → TraceChange.Good u j p d M

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem matrix_of_frame (hp : p ∈ V) (t : Frame (FibreFrame.onOpen u q x V)) :
    Function.Bijective (matrix u q c p x) := by
  unfold matrix
  rw [← FibreFrame.germs_of_open u q c p x hp]
  exact frame_basis c _ p t hp

include a b hf hM hc hr

theorem spans (k : FlatAlong u M p d) :
    FibreFrame.Spans u q c p d x ↔
      TraceChange.Good u q p d M ∧ Function.Surjective (matrix u q c p x) := by
  constructor
  · intro h
    have w := FibreFrame.bijective u q c p d a b hf hM hr k x h
    exact ⟨FibreFrame.good u q c p d x h,(onto_iff c _ p _).mpr
      (FibreFrame.generates u q c p d a b hf w hM x h)⟩
  rintro ⟨t,h⟩
  have w := (FlatFamily.bijective_iff u c d a b hf hM hr p k q).mpr
    ((TraceBase.good u q c p d a b hf).mpr t)
  exact (FibreFrame.spans_iff u q c p d a b hf w hM hc x).mpr ((onto_iff c _ p _).mp h)

theorem valid (k : FlatAlong u M p d) :
    Valid u q c p d x ↔
      TraceChange.Good u q p d M ∧ Function.Bijective (matrix u q c p x) := by
  constructor
  · rintro ⟨s,r⟩
    obtain ⟨U,i,t⟩ := (FibreFrame.adjacent u q c p d a b hf hM hc hr k x s).mpr r
    exact ⟨FibreFrame.good u q c p d x s.2,matrix_of_frame u q c p x i t⟩
  rintro ⟨t,h⟩
  have w := (FlatFamily.bijective_iff u c d a b hf hM hr p k q).mpr
    ((TraceBase.good u q c p d a b hf).mpr t)
  have sp := (spans u q c p d a b hf hM hc hr x k).mpr ⟨t,h.surjective⟩
  have e := FibreFrame.near_frame u q c p d a b hf w hM x sp
    (near_of_basis c _ p _ (grauert_on_support u a b hf hM q) h)
  obtain ⟨U,i,f⟩ := e
  have s := FibreFrame.basis_of_frame u q c p d a b hf w hM hc x i f
  exact ⟨s,(FibreFrame.adjacent u q c p d a b hf hM hc hr k x s).mp ⟨U,i,f⟩⟩
end Oka.Grauert.FrameDomain
