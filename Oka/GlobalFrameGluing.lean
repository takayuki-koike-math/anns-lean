module

public import Oka.GlobalFrameSequence

/-! A single frame on an open set from the same sections on local neighbourhoods. -/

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
variable {I : Type} [Fintype I] (x : I → (under M).H q)

include c in
theorem frame_of_local (h : ∀ y ∈ V, ∃ U : Opens Y, y ∈ U ∧ LocalRank.Frame (FibreFrame.onOpen u q x U)) :
    LocalRank.Frame (FibreFrame.onOpen u q x V) := by
  constructor
  · apply generates_of_germs c
    intro y hy
    obtain ⟨U,hu,f⟩ := h y hy
    rw [germs_of_open u q c y x hy,← germs_of_open u q c y x hu]
    exact germs_generate c f.1 hu
  intro W i a e
  funext k
  apply vanish_local
  intro y
  obtain ⟨U,hu,f⟩ := h y.val (i y.property)
  let j : W ⊓ U ≤ W := inf_le_left
  refine ⟨W ⊓ U,j,⟨y.property,hu⟩,?_⟩
  have eq : Transfer.Equation _ (FibreFrame.onOpen u q x U) (show W ⊓ U ≤ U from inf_le_right)
      (fun l => ρ S j (a l)) := by
    simpa only [Transfer.Equation,FibreFrame.onOpen,rst_rst] using Transfer.Equation.restrict _ e j
  exact congrFun (f.2 _ _ eq) k

include c in
theorem unite {Z : Y → Prop}
    (h : ∀ y ∈ E, ∃ V : Opens Y, y ∈ V ∧ LocalRank.Frame (FibreFrame.onOpen u q x V) ∧ ∀ z ∈ V, Z z) :
    ∃ U : Opens Y, E ⊆ U ∧ LocalRank.Frame (FibreFrame.onOpen u q x U) ∧ ∀ z ∈ U, Z z := by
  choose V hv fr hz using fun y : E => h y.val y.property
  refine ⟨⨆ y, V y,fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hv ⟨y,hy⟩⟩,
    frame_of_local u q c x ?_,?_⟩
  · intro z h
    obtain ⟨y,hy⟩ := Opens.mem_iSup.mp h
    exact ⟨V y,hy,fr y⟩
  · intro z h
    obtain ⟨y,hy⟩ := Opens.mem_iSup.mp h
    exact hz y z hy
end Oka.Grauert.GlobalFrame
