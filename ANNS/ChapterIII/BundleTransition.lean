module

public import ANNS.ChapterIII.BundleMatrix
public import ANNS.ChapterIII.BundleChanges
public import ANNS.ChapterIII.BundleSections

/-! # ANNS III.2.11, (142). Matrix coefficients, actions and bundle charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {κ : Type} {π₀ : Z → X} {C : Atlas Z}
    {D : CousinData.Atlas κ X Z (ComplexGL r) (H r) π₀}

/-- Biholomorphicity in the total space, on the actual trivializing neighborhoods. -/
structure ChartPair (A : Atlas X) (C : Atlas Z) (e : Trivialization (H r) π₀) : Prop where
  forward : ∀ z ∈ e.source, C.RegularAt (A.prod (plain r)) e z
  inverse : ∀ w ∈ e.target, (A.prod (plain r)).RegularAt C e.toOpenPartialHomeomorph.symm w

def Holomorphic (A : Atlas X) (C : Atlas Z)
    (D : CousinData.Atlas κ X Z (ComplexGL r) (H r) π₀) : Prop :=
  ∀ i, ChartPair A C (D.trivialization i)

def Transitions (A : Atlas X) (D : CousinData.Atlas κ X Z (ComplexGL r) (H r) π₀) : Prop :=
  ∀ i j x, x ∈ (D.trivialization i).baseSet → x ∈ (D.trivialization j).baseSet →
    ∀ a b, A.Good (fun z ↦ (D.transition i j z).val a b) x

theorem formula_142 : Transitions A D ↔ BundleAtlas.RegularAction A (plain r) D :=
  ⟨fun h i j x hi hj ↦ action_iff.mpr (matrix_iff.mpr (h i j x hi hj)),
    fun h i j x hi hj ↦ matrix_iff.mp (action_iff.mp (h i j x hi hj))⟩

theorem transitions_iff : Transitions A D ↔ GeometricDescent.IsRegular D.cocycle A.functions :=
  ⟨fun h i j ↦ gl_iff.mpr fun x hx ↦ matrix_iff.mpr (h i j x hx.1 hx.2),
    fun h i j x hi hj ↦ matrix_iff.mp (gl_iff.mp (h i j) x ⟨hi,hj⟩)⟩

theorem Holomorphic.transitions (h : Holomorphic A C D) : Transitions A D := by
  apply formula_142.mpr
  intro i j x hi hj v
  let a := D.trivialization i
  let b := D.trivialization j
  have hz : b.toOpenPartialHomeomorph.symm (x,v) ∈ a.source :=
    a.mem_source.mpr ((b.proj_symm_apply' hj).symm ▸ hi)
  have hu : (x,v) ∈ b.target := b.mem_target.mpr hj
  apply (((h i).forward _ hz).comp (F := (D.trivialization j).toOpenPartialHomeomorph.symm)
    ((h j).inverse _ hu)).congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((a.open_baseSet.inter b.open_baseSet).mem_nhds ⟨hi,hj⟩)] with w hw
  exact D.transition_formula i j w.1 hw.1 hw.2 w.2

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
