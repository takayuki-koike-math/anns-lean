module

public import Oka.Prelim

/-! # ANNS III.2.151. Compact levels and relative compactness in an open subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U W : Opens X} {Ω C : Set Y} {v : X → ℝ}

/-- All compactness assertions refer to sublevel sets in the space itself. -/
def Exhausts (v : X → ℝ) : Prop := ∀ c : ℝ, IsCompact (closure {x | v x < c})

/-- Ambient formulation on an open set. -/
def Levels (U : Opens X) (v : X → ℝ) : Prop :=
  ∀ c : ℝ, IsCompact ((U : Set X) ∩ {x | v x ≤ c})

theorem exhausts_of_le [T2Space X] (h : ∀ c, IsCompact {x | v x ≤ c}) : Exhausts v := by
  intro c
  exact (h c).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x e => (show v x < c from e).le) (h c).isClosed)

theorem closed_levels (h : Exhausts v) (e : Continuous v) (c : ℝ) :
    IsCompact {x | v x ≤ c} :=
  (h (c+1)).of_isClosed_subset (isClosed_le e continuous_const)
    (fun _ t => subset_closure (lt_of_le_of_lt t (lt_add_one c)))

theorem open_exhausts [T2Space X] (h : Levels U v) :
    Exhausts (fun x : U => v x.val) := by
  apply exhausts_of_le
  intro c
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have e : Subtype.val '' {x : U | v x.val ≤ c} = (U : Set X) ∩ {x | v x ≤ c} := by
    ext x
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩,fun a => ⟨⟨x,a.1⟩,a.2,rfl⟩⟩
  rw [e]
  exact h c

theorem pull_levels {U : Opens Y} {g : Y → ℝ} {f : X → Y} (p : IsProperMap f)
    (k : Levels U g) (a : ∀ x, x ∈ W ↔ f x ∈ U) : Levels W (g ∘ f) := by
  intro c
  have e : (W : Set X) ∩ {x | (g ∘ f) x ≤ c} = f ⁻¹' ((U : Set Y) ∩ {y | g y ≤ c}) := by
    ext x
    exact and_congr (a x) Iff.rfl
  rw [e]
  exact p.isCompact_preimage (k c)

theorem compact_trace {Z : Set Y}
    (d : IsClosed ((Subtype.val : Ω → Y) ⁻¹' Z)) (k : IsCompact C) (s : C ⊆ Ω) :
    IsCompact (C ∩ Z) := by
  have l : IsCompact ((Subtype.val : Ω → Y) ⁻¹' C) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  have e : (Subtype.val : Ω → Y) '' ((Subtype.val ⁻¹' C) ∩ (Subtype.val ⁻¹' Z)) = C ∩ Z :=
    image_preimage_eq_of_subset (s := C ∩ Z) (by rw [Subtype.range_val]; exact inter_subset_left.trans s)
  rw [← e]
  exact (l.inter_right d).image continuous_subtypeVal

theorem compact_patch {j : X → Y}
    (e : Topology.IsEmbedding (fun x : U => j x.val))
    (d : IsClosed ((Subtype.val : Ω → Y) ⁻¹' (j '' (U : Set X))))
    (k : IsCompact C) (s : C ⊆ Ω) :
    IsCompact ((U : Set X) ∩ j ⁻¹' C) := by
  let f (x : U) := j x.val
  have t : IsCompact (f ⁻¹' C) := by
    apply e.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range]
    have a : Set.range f = j '' (U : Set X) := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,i,b⟩ => ⟨⟨x,i⟩,b⟩⟩
    rw [a]
    exact compact_trace d k s
  have w : (Subtype.val : U → X) '' (f ⁻¹' C) = (U : Set X) ∩ j ⁻¹' C := by
    ext x
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩,fun a => ⟨⟨x,a.1⟩,a.2,rfl⟩⟩
  rw [← w]
  exact t.image continuous_subtypeVal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
