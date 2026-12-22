module

public import ANNS.ChapterIII.FlatCechPrimitive
public import ANNS.ChapterIII.SmoothFieldEquiv
public import ANNS.ChapterIII.SectionDolbeault

/-! # ANNS V.4.7. The primitive in the fibers of the original holomorphic bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open Atlas Hodge IsUnitaryFlat Filter Set
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped TensorProduct Matrix

abbrev HolEdges (P : Presentation A V r) (U : J → Opens X) :=
  ∀ i j, P.HolSections (U i ⊓ U j)

def HolClosed (a : HolEdges P U) : Prop :=
  ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    (a j k).val ⟨x,hj,hk⟩ - (a i k).val ⟨x,hi,hk⟩ + (a i j).val ⟨x,hi,hj⟩ = 0

def forms (a : HolEdges P U) : Edges P U :=
  fun i j => P.functionEncoding.toForm _ (a i j)

theorem forms_analytic (a : HolEdges P U) : Analytic (forms a) :=
  fun i j => (P.functionEncoding.kernelEquiv _ (a i j)).property

theorem HolClosed.closed {a : HolEdges P U} (h : HolClosed a) : Closed (forms a) := by
  intro i j k T e f l
  unfold forms
  rw [← Encoding.natural,← Encoding.natural,← Encoding.natural,← map_sub,← map_add]
  have ht : P.resHol (le_inf f l) (a j k) - P.resHol (le_inf e l) (a i k) +
      P.resHol (le_inf e f) (a i j) = 0 := by
    apply Subtype.ext
    funext x
    exact h i j k x.val (e x.property) (f x.property) (l x.property)
  rw [ht,map_zero]

theorem point_sub (s t : P.Form W 0 0) (a : P.Display) (x : X) (i : Fin r) :
    Form.point (s-t) a x i = Form.point s a x i - Form.point t a x i :=
  map_sub (evaluate (a.cut W).domain (a.e x))
    (s.val ⟨a.cut W,a.cut_in W⟩ i) (t.val ⟨a.cut W,a.cut_in W⟩ i)

theorem Splits.at_point {a : HolEdges P U} {s : ∀ i, P.Form (U i) 0 0}
    (h : Splits (forms a) s) {t : ∀ i, P.SmoothSection (U i)}
    (ht : ∀ i, P.Represents (t i).val (s i))
    (i j : J) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    (t j).val ⟨x,hj⟩ - (t i).val ⟨x,hi⟩ = (a i j).val ⟨x,hi,hj⟩ := by
  obtain ⟨d,hd⟩ := P.displays_cover x
  apply P.functionEncoding.injective d trivial _ hd
  funext l
  have hx : x ∈ U i ⊓ U j := ⟨hi,hj⟩
  have he := congrArg (fun z => Form.point z d x l) (h i j)
  rw [point_sub,Form.point_restrict _ _ _ hd hx,Form.point_restrict _ _ _ hd hx,
    ht j d x hd hj l,ht i d x hd hi l,forms,Encoding.toForm_apply _ _ _ hd hx] at he
  rw [map_sub]
  exact he

theorem section_primitive [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (u : P.IsUnitaryFlat) (hg : g.Kahler)
    (cover : iSup U = ⊤) {a : HolEdges P U} (h : HolClosed a) :
    ∃ t : ∀ i, P.SmoothSection (U i),
    (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      (t j).val ⟨x,hj⟩ - (t i).val ⟨x,hi⟩ = (a i j).val ⟨x,hi,hj⟩) ∧
    ∀ i, HessianZero u (P.smoothEquiv (U i) (t i)) := by
  obtain ⟨s,hs,hd⟩ := flat_primitive g u hg cover (forms_analytic a) h.closed
  let t := fun i => (P.smoothEquiv (U i)).symm (s i)
  have he (i : J) : P.smoothEquiv (U i) (t i) = s i :=
    (P.smoothEquiv (U i)).apply_symm_apply _
  refine ⟨t,hs.at_point (t := t) (fun i => ?_),fun i => ?_⟩
  · rw [← he i]
    exact P.smoothEquiv_eval _
  · rw [he]
    exact hd i

end ANNS.ChapterIII.FlatPrimitive
