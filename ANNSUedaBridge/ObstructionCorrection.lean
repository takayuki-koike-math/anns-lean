module

public import ANNSUedaBridge.ObstructionPresentation

/-! # ANNS IV.6.8. Correcting lifts by a degree-sheaf primitive. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

open InfinitesimalLayer
variable {s : P.JetSection C n} {V W T : Opens C}

namespace LocalLift
variable (a : LocalLift s V) (b : LocalLift s W) (d : LocalLift s T)

def adjust (f : (degree C n).group V) : LocalLift s V := by
  let z : S V (n+1) := ⟨f.val,((degree_test _).mp f.property).1⟩
  have hz (p : V) : lower p.val n (z.val p) = 0 :=
    ((degree_test _).mp f.property).2 p
  have hu : IsUnit (1-z) := by
    apply jet_unit
    intro p
    have h := one_add_unit (show lower p.val n (-z.val p) = 0 from by
      rw [map_neg,hz,neg_zero])
    rw [← sub_eq_add_neg] at h
    exact (h.map (pointValue C (n+1) p.val)).ne_zero
  refine ⟨a.j,a.sub,hu.unit * a.frame,?_⟩
  intro p
  change lower p.val n ((1-z.val p)*a.frame.val.val p) = _
  rw [map_mul,map_sub,map_one,hz,sub_zero,one_mul,a.lifts]

theorem adjust_coord (f : (degree C n).group V) (i : J) (p : C)
    (hi : p ∈ P.patches C i) (hv : p ∈ V) :
    (a.adjust f).coord i p hi hv = (1 - f.val ⟨p,hv⟩) * a.coord i p hi hv := by
  exact mul_left_comm (Ideal.Quotient.mk _ (P.coefficient i a.j p.val ⟨hi,a.sub hv⟩))
    (1 - f.val ⟨p,hv⟩) (a.frame.val.val ⟨p,hv⟩)

theorem adjust_agree (f : (degree C n).group V) (g : (degree C n).group W)
    (p : C) (hv : p ∈ V) (hw : p ∈ W)
    (h : a.error b p hv hw = g.val ⟨p,hw⟩ - f.val ⟨p,hv⟩)
    (i : J) (hi : p ∈ P.patches C i) :
    (a.adjust f).coord i p hi hv = (b.adjust g).coord i p hi hw := by
  rw [a.adjust_coord,b.adjust_coord,← a.ratio_coord b i p hi hv hw,← mul_assoc]
  apply congrArg (· * a.coord i p hi hv)
  have hz : lower p n (-(g.val ⟨p,hw⟩)) = 0 := by
    rw [map_neg,((degree_test _).mp g.property).2 ⟨p,hw⟩,neg_zero]
  have e := affine_product hz (a.error_lower b p hv hw)
  have u : 1 + a.error b p hv hw = a.ratio b p hv hw := by unfold error; abel
  rw [u,h] at e
  rw [sub_eq_add_neg,sub_eq_add_neg 1 (g.val ⟨p,hw⟩),e]
  abel

end LocalLift
end Line

end
end ANNS.ChapterIV.SmoothCurve
