module

public import ANNS.ChapterIII.CurveCanonicalTypes
public import ANNS.ChapterIII.CurveChart

/-! # ANNS III.2.178. A nowhere vanishing differential determines analytic factors in each coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

def coeff (i x : X) : ℂ :=
  (Tangent.canonical b).data.read i x (e.write x (Pi.single 0 1)) 0

theorem coeff_ne (i : X) {x : X} (hi : x ∈ (b.coord i).source) : coeff e i x ≠ 0 := by
  intro h
  let P := (Tangent.canonical b).data
  have he : P.read i x (e.write x (Pi.single 0 1)) = 0 := by
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  have hw := P.write_read (i:=i) (x:=x) hi (e.write x (Pi.single 0 1))
  rw [he,map_zero] at hw
  have hr := e.read_write (x:=x) trivial (Pi.single 0 1)
  rw [← hw,map_zero] at hr
  simpa using congrFun hr 0

theorem coeff_good (i : X) {x : X} (hi : x ∈ (b.coord i).source) : A.Good (coeff e i) x :=
  good_pi.mp (((Tangent.canonical b).data.good_iff (i:=i) hi).mp
    (e.column_good (x:=x) trivial 0)) 0

theorem coeff_change (i j : X) {x : X} (hi : x ∈ (b.coord i).source)
    (hj : x ∈ (b.coord j).source) :
    coeff e i x = (Jacobian.hol ((b.coord i).symm.trans (b.coord j)) (b.coord i x)).det *
      coeff e j x := by
  let P := (Tangent.canonical b).data
  let v := e.write x (Pi.single 0 1)
  have he := P.transition_apply (i:=i) (j:=j) hi hj (P.read j x v)
  rw [P.write_read (i:=j) hj] at he
  have ht := (congrFun he 0).symm
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_one] at ht
  rw [← Tangent.canonical_transition b i j hi hj]
  exact ht

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
