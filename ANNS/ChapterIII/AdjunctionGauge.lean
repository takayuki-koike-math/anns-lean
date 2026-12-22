module

public import ANNS.ChapterIII.LineCechPull

/-! # ANNS III.2.145 and Exercise III.3(i). Analytic changes of frame on an arbitrary common refinement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

variable {ι : Type} {W : ι → Opens X} (u : ι → X → ℂ)
    (hu : ∀ i,∀ x ∈ W i, A.Good (u i) x) (hn : ∀ i,∀ x ∈ W i,u i x ≠ 0)

def gauge : Comparison.A A.units W 0 := fun t =>
  (A.unitsEquiv _).symm (Additive.ofMul ⟨Atlas.ofGood A _ (u (t 0))
    (fun x hx => hu _ x (hx 0)),fun x => hn _ x.val (x.property 0)⟩)

theorem gauge_value {i : ι} {T : Opens X} (e : T ≤ W i) (x : T) :
    readUnit (A:=A) (point A.units.obj W (gauge u hu hn) i e) x = u i x.val := rfl

include hu hn in
theorem gauge_compare (a b : Comparison.A A.units W 1)
    (ha : d A.units W 1 a = 0) (hb : d A.units W 1 b = 0)
    (he : ∀ i j (x : meet W ![i,j]),u j x.val * readUnit (A:=A) (b ![i,j]) x =
      u i x.val * readUnit (A:=A) (a ![i,j]) x) :
    Comparison.cl a ha = Comparison.cl b hb := by
  apply (cl_change ha hb).mpr
  refine ⟨gauge u hu hn,?_⟩
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  let T := meet W ![i,j]
  have hi : T ≤ W i := fun _ hx => hx 0
  have hj : T ≤ W j := fun _ hx => hx 1
  have e := delta_zero A.units.obj W (gauge u hu hn) i j hi hj
  unfold edge part at e
  rw [res_id] at e
  change coboundary A.units.obj W 0 _ ![i,j] = a ![i,j] - b ![i,j]
  rw [e,sub_eq_sub_iff_add_eq_add]
  apply readUnit_ext
  intro x
  change readUnit (A:=A) (point A.units.obj W (gauge u hu hn) j hj) x *
    readUnit (A:=A) (b ![i,j]) x = readUnit (A:=A) (a ![i,j]) x *
    readUnit (A:=A) (point A.units.obj W (gauge u hu hn) i hi) x
  rw [gauge_value,gauge_value,mul_comm _ (u i x.val)]
  exact he i j x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction