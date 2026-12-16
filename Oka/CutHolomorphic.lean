module

public import Oka.CutPullback

/-! Exactness of the graph sequence for functions on smooth spaces of bounded embedding dimension, including the bounds for null families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}
variable {d : ℕ}



theorem hol_onto (R : Realization s k) (h : OpenCut A s k) (y : ℕ → Coeff A.R L)
    (hy : (hol sm L).zero y) :
    ∃ x, (hol sm U).rapid x ∧ Eval (hol sm L) (coeffAxis s k) x y := by
  obtain ⟨F,hF,he,hb⟩ := R.extend_null sm h ((hol_zero sm _).mp hy)
  choose a ha using fun i n => R.pull (le_refl U) (taylor (F i) n)
    (fun _ => taylor_analytic (hF i) _ _)
  let b (p : Grid) := a p.1 p.2
  have hr : Rates A b := by
    intro K r hr hl
    obtain ⟨C,hc,ht,hC⟩ := hb K r hl
    refine ⟨C,hc,ht,fun i n z => ?_⟩
    change r^n * ‖A.ev z.val (a i n)‖ ≤ _
    rw [ha]
    exact taylor_bound (hF i) (R.j z.val) hr hl (hC i z) n
  refine ⟨b,(hol_rapid sm _).mpr hr,(hol_eval sm h hr).mpr ?_⟩
  intro i p
  rw [← he]
  simp only [b,ha]
  exact taylor_sum (hF i) _ ((h _).mp p.property)

theorem hol_graph (h : OpenCut A s k) (H : SteinOpen A U)
    (D : EmbeddingDimensionLE (onOpen A U) d) :
    Graph (hol sm U) (hol sm L) (coeffAxis s k) :=
  ⟨hol_onto sm (realization h H D).some h,fun _ => hol_kernel sm h,
    fun _ => hol_vanishes sm h,fun _ => hol_growth sm s k,fun _ _ => hol_injective⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem sub_dimension (D : EmbeddingDimensionLE A d) (U : Opens X) :
    EmbeddingDimensionLE (onOpen A U) d := by
  intro p
  obtain ⟨W,hp,t,ht⟩ := D p.val
  let V := Open.down U W
  refine ⟨V,hp,fun i => ρ A.R (Open.cut U W) (t i),?_⟩
  intro T hT a
  obtain ⟨g,hg,e⟩ := ht (Open.up U T) ((Open.up_mem U p).mpr hT) a
  have eq (x : U) (hx : x ∈ V) :
      (fun j => (onOpen A U).ev (⟨x,hx⟩ : V) (ρ A.R (Open.cut U W) (t j))) =
      (fun j => A.ev (⟨x.val,hx⟩ : W) (t j)) :=
    funext fun j => A.res (Open.cut U W) _ _
  refine ⟨g,?_,?_⟩
  · rw [eq p hp]
    exact hg
  · filter_upwards [(continuous_subtypeVal.tendsto p).eventually e] with y hy hW hT'
    rw [eq y hW]
    exact hy hW ((Open.up_mem U y).mpr hT')

theorem hol_division (D : EmbeddingDimensionLE A d) :
    (structureTopology sm).GraphDivision := by
  intro U L k H s h
  exact hol_graph sm h H (sub_dimension D U)

include sm in
theorem hol_analytic (D : EmbeddingDimensionLE A d) :
    Analytic A (SheafOfModules.unit A.R) :=
  ⟨structureTopology sm,hol_montel sm,hol_division sm D⟩

def polydiscBase {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Opens V) : Base (Poly.smooth D) := by
  let _ := D.isOpen.locallyCompactSpace
  exact holBase _ (hol_division _ (domain_presentation D).dimension)

end Oka.Grauert.Cut
