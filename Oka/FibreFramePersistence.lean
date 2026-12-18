module

public import Oka.FibreFrameAdjacent

/-! Openness of spanning by specified global cohomology classes and persistence of a basis under the adjacent test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank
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
variable (e : Function.Bijective (FlatFamily.beta u M c a b q p))
variable {I : Type} [Fintype I]
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S)) (k : RegularSequence.FlatAlong u M p d)
variable (x : I → (under M).H q)
variable (flat : ∀ x, RegularSequence.FlatOver u M d x)

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem frame_mono (t : Frame (onOpen u q x V)) (j : W ≤ V) :
    Frame (onOpen u q x W) := by
  constructor
  · have r : onOpen u q x W = fun i => rst _ j (onOpen u q x V i) := by
      funext i
      simp only [onOpen,rst_rst]
    rw [r]
    intro L i
    exact Stein.Thickening.Generates.cut (g := onOpen u q x V) t.1 j i
  intro U i a e
  apply t.2 (i.trans j) a
  simpa only [Transfer.Equation,onOpen,rst_rst] using e

include a b hf hM hc hr flat

theorem persists (s : Spans u q c p d x) :
    ∀ᶠ y in 𝓝 p, Spans u q c y d x := by
  have t := FlatFamily.degree_near u c d a b hf hM hc flat hr q p
    (beta u q c p d a b hf x s)
  exact spans_near u q c p d a b hf t.self_of_nhds.1 hM hc x s (t.mono fun _ r => r.1)

theorem isOpen_spans : IsOpen {y | Spans u q c y d x} :=
  isOpen_iff_mem_nhds.mpr fun y hy => persists u q c y d a b hf hM hc hr x flat hy

theorem persist_basis (s : IsBasis u q c p d x)
    (r : ∀ j, q = j+1 → TraceChange.Good u j p d M) :
    ∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U) ∧
      ∀ y ∈ U, IsBasis u q c y d x ∧
        ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q y d M l) := by
  obtain ⟨V,hp,h⟩ := (adjacent u q c p d a b hf hM hc hr (fun z _ => flat z) x s).mpr r
  have sp := (basis_iff u q c p d x).mp s |>.1
  have t := FlatFamily.degree_near u c d a b hf hM hc flat hr q p
    (beta u q c p d a b hf x sp)
  obtain ⟨W,hw,ho,hp'⟩ := mem_nhds_iff.mp t
  let U := V ⊓ (⟨W,ho⟩ : Opens Y)
  have fr : Frame (onOpen u q x U) := frame_mono u q x h inf_le_left
  refine ⟨U,⟨hp,hp'⟩,fr,fun y hy => ?_⟩
  have w := (hw hy.2).1
  have t' := basis_of_frame u q c y d a b hf w hM hc x hy fr
  exact ⟨t',(TraceIdeal.test u q c y d a b hf hM hr (fun z _ => flat z)).mp
    (good u q c y d x ((basis_iff u q c y d x).mp t').1)⟩
end Oka.Grauert.FibreFrame
