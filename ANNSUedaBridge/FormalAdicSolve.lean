module

public import ANNS.ChapterIII.CartanSpace
public import Oka.CoverOpenStein
public import Oka.SteinRows
public import Oka.GenerationSections
public import ANNSUedaBridge.FormalSpaceCofinal

/-! # ANNS IV.2.18. Cartan lifting for a finite row of sections over a Stein open in a possibly nonreduced space -/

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

open Tower
namespace FormalSpace
open JetStage

namespace OpenTower

open Oka.Grauert Oka.Stein Oka.Transfer
variable {M : SheafOfModules.{0} (ComplexGeometry.structureSheaf R)} {I : Type} [Fintype I]

/-- View sections over B as global sections on its open subspace. -/
def asGlobal (f : I → Coherence.Sec M B) (i : I) :
    Coherence.Sec (Open.restrict B M) ⊤ :=
  (Open.sec B M ⊤).symm (rst M (Open.up_le B) (f i))

theorem epi_row {f : I → Coherence.Sec M B} (gen : Spans M f) :
    Epi (Presentation.project (asGlobal f)) := by
  apply epi_of_lifts
  intro W t x hx
  obtain ⟨L,j,i,u,a,e⟩ := (spans_iff_local f).mp gen (Open.up B W) (Open.up_le B)
    (Open.sec B M W t) x.val ((Open.up_mem B x).mpr hx)
  refine ⟨Open.down B L,Open.lift B j,u,fun l => ρ _ (Open.cut B L) (a l),?_⟩
  apply (Open.sec B M _).injective
  change (∑ l, ρ (ComplexGeometry.structureSheaf R) (Open.cut B L) (a l) •
    rst M (Open.up_mono B le_top) (rst M (Open.up_le B) (f l))) =
      rst M (Open.up_mono B (Open.lift B j)) (Open.sec B M W t)
  have t' := congrArg (rst M (Open.cut B L)) e
  rw [rst_sum,rst_rst] at t'
  refine Eq.trans ?_ t'
  apply Finset.sum_congr rfl
  intro l _
  rw [rst_smul,rst_rst,rst_rst]

theorem solve (h : IsComplexSpace R) (s : SteinOpen (ThickModel.functions h) B)
    (m : Coherent M) {f : I → Coherence.Sec M B} (gen : Spans M f)
    (x : Coherence.Sec M B) :
    ∃ a : I → Coherence.Coeff (ComplexGeometry.structureSheaf R) B, ∑ i, a i • f i = x := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let _ : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
  have hc := Open.coherent B ((coherent_iff_oka _).mp h.coherent)
  have hm := Open.coherent B ((coherent_iff_oka _).mp m)
  have t := (Generation.epi_iff (Presentation.project (asGlobal f))
    (Locality.openThick (ThickModel.thickening h) B) s
    (Presentation.tuples_coherent hc) hm).mp (epi_row gen)
  obtain ⟨a,e⟩ := t ((Open.sec B M ⊤).symm (rst M (Open.up_le B) x))
  change lin (asGlobal f) le_rfl a = _ at e
  simp only [lin,rst_id] at e
  have b : lin f (Open.up_le B) (show Row (ComplexGeometry.structureSheaf R) I
      (Open.up B ⊤) from a) = rst M (Open.up_le B) x := by
    have k := congrArg (Open.sec B M ⊤) e
    rw [map_sum] at k
    exact k
  have y := congrArg (rst M (Open.up_top B)) b
  rw [lin_cut, rst_rst, rst_id] at y
  unfold lin at y
  simp only [rst_id] at y
  exact ⟨_,y⟩

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
