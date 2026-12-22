module

public import ANNSUedaBridge.ObstructionDegree

/-! # ANNS IV.6.8. Local frames over a fixed lower-order section. -/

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

/-- One local lift, in the chart indexed by j. -/
structure LocalLift (s : P.JetSection C n) (V : Opens C) where
  j : J
  sub : V ≤ P.patches C j
  frame : (S V (n+1))ˣ
  lifts : ∀ p : V, lower p.val n (frame.val.val p) = (s.part j).val ⟨p.val,sub p.property⟩

variable {s : P.JetSection C n} {V W T : Opens C}

namespace LocalLift
variable (a : LocalLift s V)

def coord (i : J) (p : C) (hi : p ∈ P.patches C i) (hv : p ∈ V) : R p (n+1) :=
  Ideal.Quotient.mk _ (P.coefficient i a.j p.val ⟨hi,a.sub hv⟩) * a.frame.val.val ⟨p,hv⟩

theorem coord_lower (i : J) (p : C) (hi : p ∈ P.patches C i) (hv : p ∈ V) :
    lower p n (a.coord i p hi hv) = (s.part i).val ⟨p,hi⟩ := by
  unfold coord
  erw [map_mul,a.lifts ⟨p,hv⟩,s.eqn i a.j p hi (a.sub hv)]
  rfl

theorem coord_law (i j : J) (p : C) (hi : p ∈ P.patches C i) (hj : p ∈ P.patches C j)
    (hv : p ∈ V) :
    Ideal.Quotient.mk _ (P.coefficient i j p.val ⟨hi,hj⟩) * a.coord j p hj hv =
      a.coord i p hi hv := by
  unfold coord
  rw [← mul_assoc,← map_mul,P.coefficient_law i j a.j _ ⟨⟨hi,hj⟩,a.sub hv⟩]

def coordSection (i : J) (h : W ≤ P.patches C i) (k : W ≤ V) : S W (n+1) :=
  restriction C _ (homOfLE (le_inf h (k.trans a.sub))) ((P.overlap C i a.j).jet _) *
    restriction C _ (homOfLE k) a.frame.val

theorem coord_unit (i : J) (p : C) (hi : p ∈ P.patches C i) (hv : p ∈ V) :
    IsUnit (a.coord i p hi hv) :=
  (((P.overlap C i a.j).value ⟨p,hi,a.sub hv⟩).isUnit.map (Ideal.Quotient.mk _)).mul
    (a.frame.isUnit.map (evaluation C _ _ ⟨p,hv⟩))

end LocalLift
end Line

end
end ANNS.ChapterIV.SmoothCurve
