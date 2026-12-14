module

public import ANNS.ChapterI.LineRefinement
public import ANNS.ChapterI.IntegralFirstQuadrantSingles

/-! # Tracking the representative of the integral class on arbitrary refinements
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CategoryTheory Integral Integral.CechSimplicial ANNS.SmallSingular
open scoped Simplicial
universe u
variable {X κ ι : Type u} [TopologicalSpace X] {W : κ → Set X} {U : ι → Set X}
open Integral.FirstQuadrant
abbrev family (U : ι → Set X) := fun p q ↦ Cochain (sub U) ℤ q p
abbrev TotCycles (U : ι → Set X) := (bic U).total.cycles 2

theorem total_repr (T : SimplicialStars.Triangulation X ι)
    (n : Cycles (stars T)) (c : IntegralH2 X) (h : T.ordinaryAbelianCechEquiv ℤ 2 c = toH n) :
    ∃ z : TotCycles T.openStar,
      z.val = single (family T.openStar) 2 0
        (Integral.SmallSingular.constantCochain X T.openStar ℤ 2 n.val) ∧
      toTotal T.openStar 2 c = (bic T.openStar).total.classOf (bic T.openStar).d_square 2 z := by
  have hc : ∀ p (t : Fin (p+1) → T.Vertex),(⋂ i,T.openStar (t i)).Nonempty →
      PathConnectedSpace (⋂ i,T.openStar (t i)) := fun p t ht ↦ by
    let := T.tuple_intersection_contractible p t ht
    infer_instance
  let e := Integral.SmallSingular.constantGradedEquiv X T.openStar ℤ hc
  let z : TotCycles T.openStar := ⟨(e 2 n.val).val,by
    refine ⟨(bic T.openStar).edge_le_total _ (e 2 n.val).property,?_⟩
    change (bic T.openStar).d (e 2 n.val).val = 0
    have hn : Integral.CechComplexCoefficients.differential T.openStar ℤ 2 n.val = 0 := n.property
    unfold e
    rw [Integral.SmallSingular.constantGradedEquiv_d,hn,map_zero]
    rfl⟩
  refine ⟨z,rfl,?_⟩
  have H := Integral.SmallSingular.goodCoverCechEquiv_via_total X T.openStar ℤ
    T.tuple_intersection_contractible 2 (Integral.SmallSingular.ordinaryRestriction X T.openStar ℤ 2 c)
  change Integral.SmallSingular.goodCoverConstantTotalEquiv X T.openStar ℤ
    T.tuple_intersection_contractible 2 (T.ordinaryAbelianCechEquiv ℤ 2 c) = toTotal T.openStar 2 c at H
  rw [← H,h]
  rfl

def Refine.res (r : Refine W U) (q : ℕ) (m : CechCochains.Cochain U ℤ q) :
    Cochain (sub W) ℤ 0 q := r.comp 0 q (Integral.SmallSingular.constantCochain X U ℤ q m)

theorem refined_repr (T : SimplicialStars.Triangulation X ι)
    (n : Cycles (stars T)) (c : IntegralH2 X) (h : T.ordinaryAbelianCechEquiv ℤ 2 c = toH n)
    (r : Refine W T.openStar) :
    ∃ z : TotCycles W,z.val = single (family W) 2 0 (r.res 2 n.val) ∧
      toTotal W 2 c = (bic W).total.classOf (bic W).d_square 2 z := by
  obtain ⟨u,hu,he⟩ := total_repr T n c h
  let z : TotCycles W := ⟨r.hom.ambient u.val,r.hom.ambient_total _ _ u.property.1,by
    change (bic W).d (r.hom.ambient u.val) = 0
    rw [r.hom.ambient_d,show (bic T.openStar).d u.val = 0 from u.property.2,map_zero]⟩
  refine ⟨z,?_,?_⟩
  · change r.hom.ambient u.val = _
    rw [hu,Integral.FirstQuadrant.Hom.ambient_single]
    rfl
  · rw [← r.total,he]
    rfl

theorem total_equal {a b : TotCycles W} {m n : Cochain (sub W) ℤ 0 2}
    (ha : a.val = single (family W) 2 0 m) (hb : b.val = single (family W) 2 0 n)
    (p : Cochain (sub W) ℤ 0 1) (hp : differential (sub W) ℤ 0 1 p = 0)
    (he : coboundary (sub W) ℤ 0 1 p = m - n) :
    (bic W).total.classOf (bic W).d_square 2 a =
      (bic W).total.classOf (bic W).d_square 2 b := by
  rw [← sub_eq_zero,← map_sub,Integral.GradedSubcomplex.classOf_zero_iff]
  refine ⟨⟨single (family W) 1 0 p,single_diagonal _ 1 0 _⟩,?_⟩
  change (bic W).d (single (family W) 1 0 p) = a.val - b.val
  have h : (bic W).vertical 1 0 p = 0 := by
    change (-1 : ℤ)^1 • differential (sub W) ℤ 0 1 p = 0
    rw [hp,smul_zero]
  rw [ha,hb,(bic W).d_single,h,single_zero,add_zero]
  change singleLM (family W) 2 0 (coboundary (sub W) ℤ 0 1 p) = _
  rw [he,map_sub]
  rfl

end ANNS.LineClass
