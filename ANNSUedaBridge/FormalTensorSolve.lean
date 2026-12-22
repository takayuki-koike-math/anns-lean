module

public import ANNSUedaBridge.FormalModuleExact
public import Oka.GenerationSections
public import ANNS.ChapterIII.UniformRelations

/-! # ANNS IV.2.19. Solving a locally solvable system of linear equations on a Stein open -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein Oka.Transfer

theorem image_epi {X : Type} [TopologicalSpace X] {S : RingSheaf X}
    {F G : SheafOfModules.{0} S} (f : F ⟶ G) : Epi (toLocalImage f) := by
  apply epi_of_lifts
  intro V t y b
  obtain ⟨W,i,a,s,e⟩ := (show (localImage f).toSubmodule.obj (op V) from t).property y b
  exact ⟨W,i,a,s,Subtype.ext e⟩

theorem stein_lift {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {S : RingSheaf X} {F G : SheafOfModules.{0} S} {D : Functions X}
    (f : F ⟶ G) (t : Thickening S D) (u : IsStein D)
    (hf : Oka.AnalyticSheaf.Coherent S F) (hg : Oka.AnalyticSheaf.Coherent S G)
    (z : Coherence.Sec G ⊤) (l : lifts f z) : ∃ a, action f ⊤ a = z := by
  let E := localImage f
  have he := image_epi f
  have k := Oka.AnalyticSheaf.coherent_of_mono S E.ι
    (Oka.Grauert.finite_epi _ he hf.1) hg
  obtain ⟨a,e⟩ := (Generation.epi_iff _ t u hf k).mp he ⟨z,l⟩
  exact ⟨a,congrArg (action E.ι ⊤) e⟩

variable {I : Type} [Fintype I]

def LocalExpression (s : I → Coherence.Sec M B) (x : Coherence.Sec M B) : Prop :=
  ∀ p ∈ B, ∃ (V : Opens R.space) (i : V ≤ B), p ∈ V ∧
    ∃ a : I → Sections R.space V, (∑ j, a j • rst M i (s j)) = rst M i x

theorem solve (h : IsComplexSpace R) (u : SteinOpen (ThickModel.functions h) B)
    (m : Coherent M) {s : I → Coherence.Sec M B} {x : Coherence.Sec M B}
    (g : LocalExpression s x) :
    ∃ a : I → Sections R.space B, ∑ i, a i • s i = x := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let _ : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
  have hc := Open.coherent B ((coherent_iff_oka _).mp h.coherent)
  have hm := Open.coherent B ((coherent_iff_oka _).mp m)
  let v := (Open.sec B M ⊤).symm (rst M (Open.up_le B) x)
  have l : lifts (Presentation.project (OpenTower.asGlobal s)) v := by
    intro p _
    obtain ⟨W,i,w,a,e⟩ := g p.val p.property
    refine ⟨Open.down B W,le_top,w,fun l => ρ (ComplexGeometry.structureSheaf R) (Open.cut B W) (a l),?_⟩
    apply (Open.sec B M _).injective
    change (∑ l, ρ (ComplexGeometry.structureSheaf R) (Open.cut B W) (a l) •
      rst M (Open.up_mono B le_top) (rst M (Open.up_le B) (s l))) =
      rst M (Open.up_mono B le_top) (rst M (Open.up_le B) x)
    have q := congrArg (rst M (Open.cut B W)) e
    rw [rst_sum,rst_rst] at q
    rw [rst_rst]
    refine Eq.trans ?_ q
    apply Finset.sum_congr rfl
    intro r _
    rw [rst_smul,rst_rst,rst_rst]
  obtain ⟨a,e⟩ := stein_lift _ (Locality.openThick (ThickModel.thickening h) B)
    u (Presentation.tuples_coherent hc) hm v l
  change lin (OpenTower.asGlobal s) le_rfl a = _ at e
  simp only [lin,rst_id] at e
  have b : lin s (Open.up_le B) (show Row (ComplexGeometry.structureSheaf R) I
      (Open.up B ⊤) from a) = rst M (Open.up_le B) x := by
    have k := congrArg (Open.sec B M ⊤) e
    rw [map_sum] at k
    exact k
  have y := congrArg (rst M (Open.up_top B)) b
  rw [lin_cut, rst_rst, rst_id] at y
  unfold lin at y
  simp only [rst_id] at y
  exact ⟨_,y⟩
end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
