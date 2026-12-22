module

public import ANNSUedaBridge.ObstructionLocal

/-! # ANNS IV.6.8. Ratios of local lifts in any common trivialization. -/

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

def ratio (p : C) (hv : p ∈ V) (hw : p ∈ W) : R p (n+1) :=
  b.coord a.j p (a.sub hv) hw * a.frame.inv.val ⟨p,hv⟩

theorem ratio_at (p : C) (hv : p ∈ V) (hw : p ∈ W) :
    a.ratio b p hv hw * a.frame.val.val ⟨p,hv⟩ = b.coord a.j p (a.sub hv) hw := by
  have hi := congrArg (evaluation (E := ℂ × ℂ) C (n+1) V ⟨p,hv⟩) a.frame.inv_val
  rw [map_mul,map_one] at hi
  unfold ratio
  rw [mul_assoc,show a.frame.inv.val ⟨p,hv⟩ * a.frame.val.val ⟨p,hv⟩ = 1 from hi,mul_one]

theorem ratio_coord (i : J) (p : C) (hi : p ∈ P.patches C i) (hv : p ∈ V) (hw : p ∈ W) :
    a.ratio b p hv hw * a.coord i p hi hv = b.coord i p hi hw := by
  erw [coord,mul_left_comm,a.ratio_at,b.coord_law]

theorem ratio_law (p : C) (hv : p ∈ V) (hw : p ∈ W) (ht : p ∈ T) :
    a.ratio b p hv hw * b.ratio d p hw ht = a.ratio d p hv ht := by
  apply (a.coord_unit a.j p (a.sub hv) hv).mul_left_inj.mp
  rw [mul_comm (a.ratio b _ _ _),mul_assoc,a.ratio_coord,b.ratio_coord,a.ratio_coord]

theorem ratio_lower (p : C) (hv : p ∈ V) (hw : p ∈ W) : lower p n (a.ratio b p hv hw) = 1 := by
  have e := congrArg (lower p n) (a.ratio_at b p hv hw)
  rw [map_mul,b.coord_lower] at e
  have h := (a.frame.isUnit.map (evaluation (E := ℂ × ℂ) C (n+1) V ⟨p,hv⟩)).map (lower p n)
  apply h.mul_left_inj.mp
  rw [one_mul]
  exact e.trans (a.lifts ⟨p,hv⟩).symm

end LocalLift
end Line

end
end ANNS.ChapterIV.SmoothCurve
