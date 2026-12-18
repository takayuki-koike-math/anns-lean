module

public import Oka.AnalyticSpaceProductReduced
public import Oka.AnalyticSpaceOpenBase

/-! Binary products as pullbacks over the point and their behavior under open and closed embeddings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


variable {W X Y Z : AnalyticSpace}

namespace IsProduct
variable {j : W ⟶ X} {g : W ⟶ Z} (h : IsProduct j g)
variable (f : Y ⟶ X) (k : Y ⟶ Z)
def pair : Y ⟶ W := h.lift f k (toPoint_unique _ _)
theorem pair_left : h.pair f k ≫ j = f := h.lift_fst _ _ _
theorem pair_right : h.pair f k ≫ g = k := h.lift_snd _ _ _

def binaryLimit : IsLimit (BinaryFan.mk j g) :=
  BinaryFan.isLimitMk (fun s => h.pair s.fst s.snd) (fun _ => h.pair_left _ _)
    (fun _ => h.pair_right _ _) fun _ _ a b =>
      h.hom_ext (a.trans (h.pair_left _ _).symm) (b.trans (h.pair_right _ _).symm)

include h

theorem product_points (x : X) (z : Z) : ∃ w, j.base w = x ∧ g.base w = z :=
  BaseChange.pair h x z (Subsingleton.elim _ _)

theorem embedding : Topology.IsOpenEmbedding (fun w : W => (j.base w,g.base w)) := by
  refine ⟨BaseChange.embedding h,?_⟩
  have l : Function.Surjective (fun w : W => (j.base w,g.base w)) := by
    rintro ⟨x,z⟩
    obtain ⟨w,p,q⟩ := h.product_points x z
    exact ⟨w,Prod.ext p q⟩
  rw [Set.range_eq_univ.mpr l]
  exact isOpen_univ

theorem change {D : AnalyticSpace} {i : Y ⟶ Z} {u : D ⟶ W} {v : D ⟶ Y}
    (q : IsPullback u v g i) : IsProduct (u ≫ j) v := by
  have a := q.paste_horiz h
  rw [toPoint_unique (i ≫ toPoint Z) (toPoint Y)] at a
  exact a
end IsProduct

def AdmitsProduct (X Z : AnalyticSpace) : Prop := ∃ (W : AnalyticSpace) (j : W ⟶ X)
    (g : W ⟶ Z), IsProduct j g

namespace AdmitsProduct
variable (h : AdmitsProduct X Z)
include h

theorem flip : AdmitsProduct Z X := by
  obtain ⟨W,j,g,t⟩ := h
  exact ⟨W,g,j,t.flip⟩

theorem closed {i : Y ⟶ Z} (k : ClosedImmersion i) : AdmitsProduct X Y := by
  obtain ⟨W,j,g,t⟩ := h
  exact ⟨_,_,_,t.change (k.isPullback g)⟩

theorem opened {i : Y ⟶ Z} (k : OpenImmersion i) : AdmitsProduct X Y := by
  obtain ⟨W,j,g,t⟩ := h
  exact ⟨_,_,_,t.change (k.isPullback g)⟩

theorem has : HasBinaryProduct X Z := by
  obtain ⟨W,j,g,t⟩ := h
  exact ⟨⟨BinaryFan.mk j g,t.binaryLimit⟩⟩
end AdmitsProduct
end Oka.Grauert.AnalyticSpace
