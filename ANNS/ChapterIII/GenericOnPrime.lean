module

public import ANNS.ChapterIII.GenericLelongValue

/-! # ANNS III.2.103. Countable exceptional families, Baire density and simultaneous genericity -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

variable {f g : R.space → Prop}

theorem Generic.of_exception (ha : AnalyticSubset R A) (hs : A ⊂ P.val)
    (hf : ∀ x ∈ P.val \ A,f x) : Generic R P f := by
  refine ⟨fun _ ↦ A,fun _ ↦ ⟨ha,hs⟩,?_⟩
  simpa using hf

theorem Generic.mono (hf : Generic R P f) (he : ∀ x ∈ P.val, f x → g x) :
    Generic R P g := by
  obtain ⟨Z,hz,hf⟩ := hf
  exact ⟨Z,hz,fun x hx ↦ he x hx.1 (hf x hx)⟩

theorem Generic.and (hf : Generic R P f) (hg : Generic R P g) :
    Generic R P (fun x ↦ f x ∧ g x) := by
  obtain ⟨Z,hz,hf⟩ := hf
  obtain ⟨Y,hy,hg⟩ := hg
  refine ⟨fun j ↦ Z j ∪ Y j,fun j ↦ ⟨analytic_union (hz j).1 (hy j).1,
    union_subset (hz j).2.1 (hy j).2.1,?_⟩,?_⟩
  · intro hs
    exact (P.property.2.1.2 _ _ (hz j).1 (hy j).1 hs).elim (hz j).2.2 (hy j).2.2
  rintro x ⟨hx,he⟩
  refine ⟨hf _ ⟨hx,?_⟩,hg _ ⟨hx,?_⟩⟩
  · exact fun hm ↦ he ((iUnion_mono fun _ ↦ subset_union_left) hm)
  exact fun hm ↦ he ((iUnion_mono fun _ ↦ subset_union_right) hm)

theorem Generic.dense (hf : Generic R P f) (h : IsComplexSpace R) :
    Dense {x : P.val | f x.val} := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  let _ := (Weil.Component.closed P).locallyCompactSpace
  obtain ⟨Z,hz,he⟩ := hf
  let E (j : ℕ) : Set P.val := Subtype.val ⁻¹' (Z j)ᶜ
  have ho (j : ℕ) : IsOpen (E j) :=
    (analytic_closed (hz j).1).isOpen_compl.preimage continuous_subtypeVal
  have hd (j : ℕ) : Dense (E j) := by
    intro x
    dsimp only [E]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe,← sdiff_eq,
      P.property.2.1.dense h P.property.1 (hz j).1 (hz j).2.2]
    exact x.property
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx
  refine he x.val ⟨x.property,?_⟩
  rintro h'
  obtain ⟨j,hj⟩ := mem_iUnion.mp h'
  exact (mem_iInter.mp hx j) hj

theorem Generic.exists (hf : Generic R P f) (h : IsComplexSpace R) :
    ∃ x ∈ P.val,f x := by
  let _ := (Weil.Component.nonempty P).to_subtype
  obtain ⟨x,hx⟩ := (hf.dense h).nonempty
  exact ⟨_,x.property,hx⟩

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
