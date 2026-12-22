module

public import ANNS.ChapterIII.SteinSeparated
public import ANNS.ChapterIII.OkaModelValues
public import ANNS.ChapterIII.SteinSpaceCriterion

/-! # ANNS III.2.187. Cofinal Stein neighbourhoods of a finite set, including nilpotents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts

open Oka Oka.Stein Oka.Transfer Oka.Grauert Set
variable {D I : Type} [TopologicalSpace D] {F : Functions D}
variable {U W : Opens D} {V : I → Opens D}

theorem refine_finite [T2Space D] {L : Set D} (k : L.Finite) (l : L ⊆ U)
    (P : Opens D → Prop)
    (b : ∀ (x : D) (V : Opens D), x ∈ V → ∃ W : Opens D, W ≤ V ∧ x ∈ W ∧ P W) :
    ∃ V : L → Opens D, (∀ i, V i ≤ U ∧ i.val ∈ V i ∧ P (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → i = j := by
  obtain ⟨N,h,e⟩ := k.t2_separation
  let B (i : L) : Opens D := U ⊓ ⟨N i.val,(h i.val).2⟩
  choose V a r p using fun i : L => b i.val (B i) ⟨l i.property,(h i.val).1⟩
  exact ⟨V,fun i => ⟨(a i).trans inf_le_left,r i,p i⟩,
    fun i j x hx hy => Subtype.ext
      (e.elim_set i.property j.property x (a i hx).2 (a j hy).2)⟩

open Oka.Grauert.AnalyticSpace

theorem finite_stein {X : AnalyticSpace} {L : Set X} (k : L.Finite)
    {U : Opens X} (l : L ⊆ U) :
    ∃ W : Opens X, W ≤ U ∧ L ⊆ W ∧ SteinOpen X.A W := by
  obtain ⟨V,e,d⟩ := refine_finite k l (SteinOpen X.A) X.atlas
  let := k.to_subtype
  let W := iSup V
  let P (i) := Open.down W (V i)
  have t (i) : V i ≤ W := le_iSup V i
  have a (i) := Presentation.down_stein (t i) (e i).2.2
  have c (x : W) : ∃ i, x ∈ P i := by
    obtain ⟨i,hx⟩ := (show ∃ i, x.val ∈ V i from Opens.mem_iSup.mp x.property)
    exact ⟨i,hx⟩
  let : LocallyCompactSpace W := (OpenPart.space (X := X) W).compact_neighbourhoods
  refine ⟨W,iSup_le (fun i => (e i).1),fun y hy => t ⟨y,hy⟩ (e ⟨y,hy⟩).2.1,?_⟩
  exact disjoint_stein c (fun i j z => d i j z.val) a (OpenPart.space (X := X) W).atlas
    (fun i => ⟨⟨i.val,t i (e i).2.1⟩,(e i).2.1⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts

