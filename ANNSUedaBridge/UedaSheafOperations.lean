module

public import ANNSUedaBridge.UedaInvertibleClass
public import ANNS.ChapterII.RankDescentEvaluation

/-! # ANNS IV.6.4–5. Representatives by invertible modules, tensor, dual and pullback. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

variable {l : Pic T}
open CategoryTheory.Limits
attribute [local instance] preserves
open Descent
abbrev Inv (R : LocRingSpC) := Descent.Line R.space.toRingedSpace

abbrev cl (L : Inv R) : Pic R := Descent.lineClass L.val L.property

theorem exists_line (p : Pic R) : ∃ L : Inv R,cl L = p := Quotient.exists_rep p

def back (f : T ⟶ R) (L : Inv R) : Inv T :=
  ⟨_,FramePullback.invertible (under f) L.property⟩

theorem pull_cl (f : T ⟶ R) (L : Inv R) :
    pull f (cl L) = cl (back f L) := FramePullback.picMap_apply (under f) L.property

def difference (L M : Inv R) : Inv R :=
  ⟨(Modules.tensor (InternalHom.dual M.val)).obj L.val,
    Framing.invertible_tensor L.property (RankDescent.dual_rank M.property)⟩

theorem cl_difference (L M : Inv R) :
    cl (difference L M) = cl L - cl M := by
  unfold cl difference
  rw [Framing.remark_3_104_tensor L.property (RankDescent.dual_rank M.property),
    RankDescent.dual_class M.property,sub_eq_add_neg]

abbrev neutral (R : LocRingSpC) : Inv R := ⟨_,unit_invertible _⟩

theorem trivial (L : Inv R) :
    cl L = 0 ↔ Nonempty (L.val ≅ (neutral R).val) := by
  rw [← unit_class R.space.toRingedSpace]
  exact class_eq_iff _ _

theorem germ_iso (h : base f ⊆ (U : Set R.space)) (k : base f ⊆ (V : Set R.space))
    (L : Inv (R.restrict U)) (M : Inv (R.restrict V)) :
    germ h (cl L) = germ k (cl M) ↔
      ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (i : W ≤ U) (j : W ≤ V),
        Nonempty ((back (nest i) L).val ≅ (back (nest j) M).val) := by
  rw [germ_eq]
  simp only [pull_cl,cl,class_eq_iff]

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
