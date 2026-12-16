module

public import ANNS.ChapterII.GoodDegreeSubdivision

/-! # ANNS II.3.85. Loop evaluation on the common refinement of an arbitrary atlas and a good cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

open scoped Classical
open Coordinates

variable {κ : Type u} {V : κ → Opens X}

def adjust (w : A (GX X G) U 0) (i : ι) (x : X) : G :=
  if h : x ∈ U i then (point (GX X G).obj U w i le_rfl).val ⟨x,h⟩ else 0

theorem adjust_path (w : A (GX X G) U 0) (i : ι) {x y : X}
    (p : Path x y) (hp : Set.range p ⊆ U i) :
    adjust w i x = adjust w i y := by
  let q := point (GX X G).obj U w i le_rfl
  have e : IsLocallyConstant (fun t ↦ adjust w i (p t)) := by
    rw [show (fun t ↦ adjust w i (p t)) = fun t ↦ q.val ⟨p t,hp ⟨t,rfl⟩⟩ from
      funext fun t ↦ dite_eq_left (hp ⟨t,rfl⟩)]
    exact IsLocallyConstant.comp_continuous q.property (p.continuous.subtype_mk _)
  simpa only [p.source,p.target] using e.apply_eq_of_preconnectedSpace 0 1

theorem adjust_diff (w : A (GX X G) U 0) (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    adjust w j x - adjust w i x = entry (d (GX X G) U 0 w) i j x := by
  unfold adjust entry
  rw [dite_eq_left hi,dite_eq_left hj,dite_eq_left (show x ∈ U i ⊓ U j from ⟨hi,hj⟩)]
  let y : ↥(U i ⊓ U j) := ⟨x,hi,hj⟩
  exact (congrArg (eval G y)
    (OrderedCech.delta_zero (GX X G).obj U w i j inf_le_left inf_le_right)).symm

theorem entry_pull (a : A (GX X G) V 1) (r : Refinement V U)
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    entry (pull (GX X G).obj r 1 a) i j x = entry a (r.index i) (r.index j) x := by
  have hx : x ∈ meet U ![i,j] := by intro k; fin_cases k; exact hi; exact hj
  exact (entry_eq _ ![i,j] ⟨x,hx⟩).trans
    (entry_eq a (r.index ∘ ![i,j]) ⟨x,refine_le r _ hx⟩).symm

theorem refined_potentials (hu : iSup U = ⊤) (h : Good U) (hv : iSup V = ⊤)
    (a : A (GX X G) V 1) (ha : d (GX X G) V 1 a = 0) (c : SingularCycles X G)
    (e : singularToSheaf hu h G 1 (singularClass c) = kappa (GX X G) 1 hv (cl a ha)) :
    ∃ v : ι × κ → X → G,
      (∀ i j x, x ∈ grid U V i → x ∈ grid U V j → v j x - v i x =
        entry (pull (GX X G).obj (cols U V) 1 a) i j x) ∧
      (∀ i {x y : X} (p : Path x y), Set.range p ⊆ grid U V i →
        c.val (pathSimplex p) = v i x - v i y) := by
  obtain ⟨w⟩ := coordinates a (trivializing_of_good h) hv ha
  have ee : singularToCech hu h G 1 (singularClass c) = cl (w.cochain hv) (w.closed hv) :=
    degree_one_inj _ hu (e.trans (w.same_class hv hu ha).symm)
  obtain ⟨v,hv',hp⟩ := potentials hu h _ _ c ee
  refine ⟨fun i x ↦ v i.1 x - adjust w.correction i x,?_,?_⟩
  · intro i j x hi hj
    have B := adjust_diff w.correction i j x hi hj
    rw [w.correction_eq hv] at B
    have E : ∀ a b : A (GX X G) (grid U V) 1,
        entry (a-b) i j x = entry a i j x - entry b i j x := by
      intro a b
      unfold entry
      rw [dite_eq_left (show x ∈ grid U V i ⊓ grid U V j from ⟨hi,hj⟩),
        dite_eq_left (show x ∈ grid U V i ⊓ grid U V j from ⟨hi,hj⟩),
        dite_eq_left (show x ∈ grid U V i ⊓ grid U V j from ⟨hi,hj⟩)]
      rfl
    rw [E,entry_pull _ (rows U V) i j x hi hj] at B
    change _ = entry (w.cochain hv) i.1 j.1 x - _ at B
    rw [← hv' i.1 j.1 x hi.1 hj.1] at B
    rw [sub_sub_sub_comm,B,sub_sub_cancel]
  · intro i x y p hq
    dsimp only
    rw [hp i.1 p (hq.trans Set.inter_subset_left),adjust_path w.correction i p hq,sub_sub_sub_cancel_right]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
