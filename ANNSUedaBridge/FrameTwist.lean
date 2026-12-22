module

public import ANNSUedaBridge.FrameDetection

/-! # ANNS IV.8.7. Simultaneous multiplication of local lifts by a global unit. -/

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

open GlobalJet
variable (u : (Space C (n+1))ˣ)

def twist : LocalLift (s.twist (unitRestriction C n u).val) V where
  j := a.j
  sub := a.sub
  frame := Units.map (restriction C (n+1) (homOfLE (show V ≤ ⊤ from le_top))).toMonoidHom u *
    a.frame
  lifts := by
    intro p
    change lower p.val n (ev p.val _ u.val * a.frame.val.val p) = _
    rw [map_mul,a.lifts]
    rfl

theorem twist_coord (i : J) (p : C) (hi : p ∈ P.patches C i) (hv : p ∈ V) :
    (a.twist u).coord i p hi hv = ev p (n+1) u.val * a.coord i p hi hv :=
  mul_left_comm (Ideal.Quotient.mk _ (P.coefficient i a.j p.val ⟨hi,a.sub hv⟩))
    (ev p (n+1) u.val) (a.frame.val.val ⟨p,hv⟩)

theorem twist_error (p : C) (hv : p ∈ V) (hw : p ∈ W) :
    (a.twist u).error (b.twist u) p hv hw = a.error b p hv hw := by
  unfold error
  congr 1
  apply ((a.twist u).coord_unit a.j p (a.sub hv) hv).mul_left_inj.mp
  rw [(a.twist u).ratio_coord,b.twist_coord,a.twist_coord,mul_left_comm (a.ratio b p hv hw),
    a.ratio_coord]

end LocalLift
end Line

end
end ANNS.ChapterIV.SmoothCurve
