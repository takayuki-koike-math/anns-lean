module

public import ANNSUedaBridge.ObstructionRatio

/-! # ANNS IV.6.8. The additive discrepancy is a section of the degree sheaf. -/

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

/-- The additive discrepancy used in IV.6.8, with σⱼ=(1+cᵢⱼ)σᵢ. -/
def error (p : C) (hv : p ∈ V) (hw : p ∈ W) := a.ratio b p hv hw - 1

theorem error_lower (p : C) (hv : p ∈ V) (hw : p ∈ W) :
    lower p n (a.error b p hv hw) = 0 := by
  rw [error,map_sub,map_one,a.ratio_lower,sub_self]

theorem error_add (p : C) (hv : p ∈ V) (hw : p ∈ W) (ht : p ∈ T) :
    a.error b p hv hw + b.error d p hw ht = a.error d p hv ht := by
  have e := affine_product (a.error_lower b p hv hw) (b.error_lower d p hw ht)
  have h (q : R p (n+1)) : 1 + (q - 1) = q := by abel
  unfold error at *
  rw [h,h,a.ratio_law] at e
  rw [e]
  abel

def difference (h : T ≤ V) (k : T ≤ W) : (degree C n).group T := by
  let t : S T (n+1) := b.coordSection a.j (h.trans a.sub) k *
    restriction C _ (homOfLE h) a.frame.inv - 1
  refine ⟨fun p => a.error b p.val (h p.property) (k p.property),?_⟩
  exact (degree_test _).mpr ⟨t.property,fun p => a.error_lower b p.val _ _⟩

end LocalLift
end Line

end
end ANNS.ChapterIV.SmoothCurve
