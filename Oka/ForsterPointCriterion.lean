module

public import Oka.ForsterPointTest
public import Oka.ForsterPointValue

/-! The determinant test for a represented parameter vanishes exactly when its global function fails to separate the two points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
open First

variable (C : FrameCover (unit X) 1 d) {u a : C.Parameters} {s : Coeff X.R ⊤}

theorem point_zero (hu : C.Represents u.val (1 : Coeff X.R ⊤))
    (ha : C.Represents a.val s) (i j : C.T) {x y : X}
    (hx : x ∈ (C.F i).U) (hy : y ∈ (C.F j).U) :
    (C.pointTest u i j).eval a ((C.F i).center hx,(C.F j).center hy) = 0 ↔
      X.A.val (X.T.map ⊤ s) x = X.A.val (X.T.map ⊤ s) y := by
  have lx := (C.F i).point_value hx (u.val i) _ (hu i x hx)
  have ly := (C.F j).point_value hy (u.val j) _ (hu j y hy)
  have l (z : X) : X.A.val (X.T.map ⊤ (1 : Coeff X.R ⊤)) z = 1 := by
    rw [map_one]
    exact map_one (X.A.ev ⟨z,trivial⟩)
  rw [l] at lx ly
  rw [(C.F i).point_value hx (a.val i) s (ha i x hx),
    (C.F j).point_value hy (a.val j) s (ha j y hy)]
  exact determinant _ _ _ _ _ _ lx ly
where
  determinant (a b u v r t : ℂ) (hu : 1 = u*r) (hv : 1 = v*t) :
      a*v - b*u = 0 ↔ a*r = b*t := by
    constructor
    · intro h
      calc
        a*r = (a*v) * r * t := by linear_combination (a*r) * hv
        _ = (b*u) * r * t := by rw [sub_eq_zero.mp h]
        _ = b*t := by linear_combination -(b*t) * hu
    · intro h
      linear_combination (a*v) * hu - (b*u) * hv + (u*v) * h

theorem detected (H : IsStein X.A) (hu : C.Represents u.val (1 : Coeff X.R ⊤))
    (i j : C.T) {x y : X} (hx : x ∈ (C.F i).U) (hy : y ∈ (C.F j).U) (h : x ≠ y) :
    ∃ a, (C.pointTest u i j).eval a ((C.F i).center hx,(C.F j).center hy) ≠ 0 := by
  obtain ⟨s,hs⟩ := H.separate x y h
  obtain ⟨a,rfl⟩ := X.T.map_surjective H X.coherent s
  obtain ⟨b,hb⟩ := C.lift a
  exact ⟨b,fun h => hs ((C.point_zero hu hb i j hx hy).mp h)⟩

end FrameCover
end Oka.Grauert.Forster
