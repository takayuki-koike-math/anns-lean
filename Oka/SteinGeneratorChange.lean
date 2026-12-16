module

public import Oka.PolyhedronLifts
public import Oka.SpanChange

/-! Transfer of the local change-of-generators lemma through a finite presentation
of the space. The coefficients need only be invertible at the specified point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


variable {M : SheafOfModules.{0} A.R} [Fintype J]
open Cartan.Sec

theorem changed (H : IsStein A) (hp : p ∈ P.outer) (hu : p ∈ U)
    {g f : J → Transfer.Sec M U} (hg : Spans M g) (m : J → J → Coeff A.R U)
    (he : ∀ j, (∑ i, m j i • g i) = f j)
    (hm : ∀ j i, A.ev ⟨p,hu⟩ (m j i) = if j = i then 1 else 0) :
    ∃ W : Opens X, ∃ i : W ≤ U, p ∈ W ∧ Spans M (fun j => rst M i (f j)) := by
  obtain ⟨Y,_,hy,k⟩ := P.shrink_point (P.dom_top hp) hu
  let q := P.atY (Y := Y) ⟨p,hy⟩
  obtain ⟨Z,i,hz,b,hb⟩ := P.lift_row H q.val q.property
    (fun t : J × J => ρ A.R k (m t.1 t.2))
  have hpZ : p ∈ P.dom Z := (P.mem _).mpr ⟨hp,mem_region.mpr hz⟩
  let l := (P.dom_mono i).trans k
  let g' (j : J) : Vec (P.pushed H M) Unit Z :=
    fun _ => (P.upstairs H M Z).symm (rst M l (g j))
  let f' (j : J) : Vec (P.pushed H M) Unit Z :=
    fun _ => (P.upstairs H M Z).symm (rst M l (f j))
  have h' : Cartan.Sec.Spans (all _) le_top g' :=
    P.spans_down H _ (Spans.restrict hg l)
  have hh (j : J) : combine g' (fun a => b (j,a)) = f' j := by
    funext u
    apply (P.upstairs H M Z).injective
    change P.upstairs H M Z (combine g' (fun a => b (j,a)) ()) = rst M l (f j)
    rw [combine_apply,map_sum,← he,rst_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [up_scale,hb,Transfer.rr,rst_smul]
    rfl
  have hm' (j a : J) : eval ⟨q.val,hz⟩ (b (j,a)) = if j = a then 1 else 0 := by
    change eval (P.atY (Y := Z) ⟨p,hpZ⟩) _ = _
    rw [← P.ev_pull H,hb,A.res,A.res]
    exact hm j a
  obtain ⟨W,r,hw,hw'⟩ := h'.changed (f := f') (fun _ => trivial)
    (fun j a => b (j,a)) hh hz hm'
  refine ⟨P.dom W,(P.dom_mono r).trans l,(P.mem _).mpr ⟨hp,mem_region.mpr hw⟩,?_⟩
  have h'' : Spans M (fun j => rst M (P.dom_mono r) (rst M l (f j))) :=
    P.spans_up H _ hw'
  intro T j s x hx
  simpa only [rst_rst] using h'' j s x hx

end Oka.Stein.Piece
