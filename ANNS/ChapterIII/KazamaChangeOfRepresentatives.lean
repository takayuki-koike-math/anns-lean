module

public import ANNS.ChapterIII.KazamaPluriForms
public import ANNS.ChapterIII.KazamaHolomorphicForms

/-! # ANNS III.2.203. Passing between functions and forms in the double potential criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

abbrev PluriSplit (A : Atlas X) (U W : Opens X) : Prop :=
  ∀ s : A.Ring (U ⊓ W), ∃ l r : X → ℂ,
    A.PluriharmonicOn l U ∧ A.PluriharmonicOn r W ∧ ∀ y : ↥(U ⊓ W), r y - l y = s.val y

abbrev KernelSplit (A : Atlas X) (U W : Opens X) : Prop :=
  ∀ s : Sections A (U ⊓ W) 0 0, anti s = 0 →
    ∃ (l : Sections A U 0 0) (r : Sections A W 0 0),
      hessian l = 0 ∧ hessian r = 0 ∧
        cut (inf_le_right : U ⊓ W ≤ W) r - cut (inf_le_left : U ⊓ W ≤ U) l = s

theorem Represents.eqOn {v : Sections A U 0 0} (h : Represents v f) (k : Represents v g) :
    EqOn f g U := by
  intro x hx
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  exact (Function.LeftInverse.injective (constant_unit a.dim)) <|
    (h (a.cut U) (a.cut_in U) x ⟨ha,hx⟩).symm.trans (k (a.cut U) (a.cut_in U) x ⟨ha,hx⟩)

theorem kernel_iff_pluri (A : Atlas X) (U W : Opens X) :
    KernelSplit A U W ↔ PluriSplit A U W := by
  constructor
  · intro h s
    obtain ⟨v,hv,h₀⟩ := closed_of_hol s
    obtain ⟨l,r,hl,hr,e⟩ := h v h₀
    obtain ⟨f,hf⟩ := exists_rep l
    obtain ⟨g,hg⟩ := exists_rep r
    refine ⟨f,g,hf.pluri_iff.mpr hl,hg.pluri_iff.mpr hr,fun y => ?_⟩
    have b := (hg.cut (inf_le_right : U ⊓ W ≤ W)).sub (hf.cut inf_le_left)
    rw [e] at b
    exact (b.eqOn hv y.property).trans (Atlas.extend_eq s y)
  intro h v hv
  obtain ⟨s,hs⟩ := hol_of_closed hv
  obtain ⟨f,g,hf,hg,e⟩ := h s
  obtain ⟨l,hl,hl₀⟩ := form_of_pluri hf
  obtain ⟨r,hr,hr₀⟩ := form_of_pluri hg
  refine ⟨l,r,hl₀,hr₀,?_⟩
  have b := (hr.cut (inf_le_right : U ⊓ W ≤ W)).sub (hl.cut inf_le_left)
  exact (b.congr fun y hy => (e ⟨y,hy⟩).trans (Atlas.extend_eq s ⟨y,hy⟩).symm).unique hs

end ANNS.ChapterIII.Kazama.Potentials
