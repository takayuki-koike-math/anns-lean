module

public import ANNS.ChapterI.LineExponential
public import ANNS.ChapterI.CellSubdivision

/-! # Nonvanishing sections on slabs of a homotopy
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open unitInterval CousinData
variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cocycle ι X ℂˣ} {F : Y → X} {V W : Set Y} {u v : ι → Y → ℂˣ}
/-- Coordinates of a nonzero section of the pullback of the given line
bundle to S. The cocycle is arbitrary, not necessarily flat. -/
structure Frame (c : Cocycle ι X ℂˣ) (F : Y → X) (S : Set Y) (u : ι → Y → ℂˣ) : Prop where
  cont : ∀ i,ContinuousOn (u i) (S ∩ F ⁻¹' c.U i)
  compat : ∀ i j y,y ∈ S → F y ∈ c.U i → F y ∈ c.U j →
    u i y = c.transition i j (F y) * u j y

theorem Frame.mono (h : Frame c F V u) (hs : W ⊆ V) : Frame c F W u :=
  ⟨fun i ↦ (h.cont i).mono (inter_subset_inter hs Subset.rfl),fun i j y h' ↦ h.compat i j y (hs h')⟩

theorem from_chart (c : Cocycle ι X ℂˣ) (j : ι) (hF : Continuous F) (hm : MapsTo F V (c.U j))
    {a : Y → ℂˣ} (ha : ContinuousOn a V) :
    Frame c F V (fun i y ↦ c.transition i j (F y) * a y) := by
  constructor
  · intro i
    exact ((c.continuousOn_transition i j).comp (hF.continuousOn (s := V ∩ F ⁻¹' c.U i))
      (fun _ h ↦ ⟨h.2,hm h.1⟩)).mul (ha.mono inter_subset_left)
  · intro i k y hy hi hk
    rw [← mul_assoc,c.cocycle i k j _ hi hk (hm hy)]

variable {H : I × Y → X} {a b : I} {s : ι → I × Y → ℂˣ}

def slab (V : Set Y) (a : I) := Iic a ×ˢ V

theorem gate {Z : Type*} [TopologicalSpace Z] {S : Set (I × Y)} {f g : I × Y → Z}
    (hf : ContinuousOn f (S ∩ {z | z.1 ≤ a})) (hg : ContinuousOn g (S ∩ {z | a ≤ z.1}))
    (he : ∀ y,(a,y) ∈ S → f (a,y) = g (a,y)) :
    ContinuousOn (fun z ↦ if z.1 ≤ a then f z else g z) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_if_le (continuous_fst.comp continuous_subtypeVal) continuous_const
    (f' := fun z : S ↦ f z.val) (g' := fun z : S ↦ g z.val)
  · exact hf.comp continuous_subtypeVal.continuousOn (fun z h ↦ ⟨z.property,h⟩)
  · exact hg.comp continuous_subtypeVal.continuousOn (fun z h ↦ ⟨z.property,h⟩)
  · rintro ⟨⟨t,y⟩,hy⟩ (ht : t = a)
    subst t
    exact he y hy

theorem extend_slab (hH : Continuous H) (h : Frame c H (slab V a) s)
    (hab : a ≤ b) (j : ι) (hj : MapsTo H (Icc a b ×ˢ V) (c.U j)) :
    ∃ v : ι → I × Y → ℂˣ, Frame c H (slab V b) v ∧ ∀ i y,v i (0,y) = s i (0,y) := by
  let T (i : ι) (z : I × Y) := c.transition i j (H z) * s j (a,z.2)
  have ht : Frame c H (Icc a b ×ˢ V) T := from_chart c j hH hj
    ((h.cont j).comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun z hz ↦ ⟨⟨le_rfl,hz.2⟩,hj ⟨⟨le_rfl,hab⟩,hz.2⟩⟩))
  refine ⟨fun i z ↦ if z.1 ≤ a then s i z else T i z,?_,fun i y ↦ ite_eq_left zero_le⟩
  constructor
  · intro i
    apply gate
    · exact (h.cont i).mono fun z hz ↦ ⟨⟨hz.2,hz.1.1.2⟩,hz.1.2⟩
    · exact (ht.cont i).mono fun z hz ↦ ⟨⟨⟨hz.2,hz.1.1.1⟩,hz.1.1.2⟩,hz.1.2⟩
    · intro y hy
      exact h.compat i j _ ⟨le_rfl,hy.1.2⟩ hy.2 (hj ⟨⟨le_rfl,hab⟩,hy.1.2⟩)
  · intro i k z hz hi hk
    split
    case isTrue hle => exact h.compat i k z ⟨hle,hz.2⟩ hi hk
    case isFalse hle => exact ht.compat i k z ⟨⟨(not_le.mp hle).le,hz.1⟩,hz.2⟩ hi hk

end ANNS.LineClass
