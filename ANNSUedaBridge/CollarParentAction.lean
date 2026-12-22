module

public import ANNSUedaBridge.CollarParentClass

/-! # ANNS III.3.12. The coordinate identity for the parent map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


/-- The backward construction. On the upper part of the strip the resulting
map is the translation by −1, expressed in the straightened coordinate. -/
theorem Collar.parent_action (d : Collar A F J) (hp : Periodic F 1) (hv : Allowed A v)
    (hw : -1/16 < w.re) (h : J w = J v - 1)
    (ht : deck A v ≠ 1) (hu : deck A w ≠ 1) :
    parent A F J (project A v) = project A w := by
  have ha := zero_lt_one.trans_le d.long
  obtain ⟨hz,hz',e⟩ := project_formula ha ht
  rw [parent,adjusted_off hz hz',d.raw_value hp hv e.symm,d.slide_eq hp hv hw h,deck_sub]
  exact project_action (node_ne ha) (deck_ne _ _) ht hu

end Renormalization
end
end ANNS.ChapterIII.Dynamics
