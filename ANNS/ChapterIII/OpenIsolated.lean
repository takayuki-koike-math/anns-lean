module

public import ANNS.ChapterIII.OpenPrincipalData

/-! # ANNS III.2, pp. 515 and 517–518. Prescribed isolated singularities, allowing an arbitrary closed discrete set. -/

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

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

variable {S : Set X} {p : S → X → ℂ}

theorem near_points {q : S → X → Prop}
    (hd : IsDiscrete S) (hq : ∀ i,∀ᶠ y in 𝓝[≠] i.val,q i y) :
    ∃ W : S → Opens X,(∀ i,i.val ∈ W i) ∧ (∀ i y,y ∈ W i → y ∈ S → y = i.val) ∧
      ∀ i y,y ∈ W i → y ≠ i.val → q i y := by
  have h (i : S) : ∃ V : Opens X,i.val ∈ V ∧ (∀ y ∈ V,y ∈ S → y = i.val) ∧
      ∀ y ∈ V,y ≠ i.val → q i y := by
    obtain ⟨U,hu,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd i.val i.property
    have hi : i.val ∈ U ∩ S := he.symm ▸ mem_singleton i.val
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp
      (inter_mem (hu.mem_nhds hi.1) (eventually_nhdsWithin_iff.mp (hq i)))
    exact ⟨⟨V,ho⟩,hx,fun y hy hs => show y ∈ {i.val} from he ▸
      (show y ∈ U ∩ S from ⟨(hV hy).1,hs⟩),fun _ hy => (hV hy).2⟩
  choose W hp hA hB using h
  exact ⟨W,hp,hA,hB⟩

def patch (hc : IsClosed S) (W : S → Opens X) : Option S → Opens X
  | none => ⟨Sᶜ,hc.isOpen_compl⟩
  | some i => W i

theorem cover (hc : IsClosed S) {W : S → Opens X} (hW : ∀ i,i.val ∈ W i) :
    iSup (patch hc W) = ⊤ := by
  apply top_unique
  intro x _
  by_cases h : x ∈ S
  · exact Opens.mem_iSup.mpr ⟨some ⟨x,h⟩,hW ⟨x,h⟩⟩
  exact Opens.mem_iSup.mpr ⟨none,h⟩

theorem distinct {W : S → Opens X} (hc : IsClosed S)
    (he : ∀ i y,y ∈ W i → y ∈ S → y = i.val) {i j : Option S} (h : i ≠ j)
    (hi : x ∈ patch hc W i) (hj : x ∈ patch hc W j) : x ∉ S := by
  intro hx
  cases i with
  | none => exact hi hx
  | some i =>
    cases j with
    | none => exact hj hx
    | some j => exact h (congrArg some (Subtype.ext ((he i x hi hx).symm.trans (he j x hj hx))))

/-- Prescribe any collection of punctured holomorphic germs modulo holomorphic germs. -/
theorem prescribed (h0 : Subsingleton (Hs (functions M) 1))
    (hc : IsClosed S) (hd : IsDiscrete S) (hp : ∀ i,∀ᶠ y in 𝓝[≠] i.val,M.Good (p i) y) :
    ∃ f : X → ℂ,(∀ x ∉ S,M.Good f x) ∧ ∀ i,M.Good (f - p i) i.val := by
  obtain ⟨W,hW,he,hu⟩ := near_points (q:=fun i y => M.Good (p i) y) hd hp
  let P : Option S → X → ℂ := fun i => i.elim 0 p
  have hg (i : Option S) (x : X) (hi : x ∈ patch hc W i) (hx : x ∉ S) : M.Good (P i) x := by
    cases i with
    | none => exact analyticAt_const
    | some i => exact hu i x hi (fun e => hx (mem_of_eq_of_mem e i.property))
  have h : Compatible M (patch hc W) P := by
    intro i j x hi hj
    by_cases h : i = j
    · rw [h,sub_self]; exact analyticAt_const
    have hx := distinct hc he h hi hj
    exact AnalyticAt.sub (hg j x hj hx) (hg i x hi hx)
  obtain ⟨f,hf⟩ := additive_cousin (cover hc hW) h h0
  refine ⟨f,fun x hx => ?_,fun i => hf (some i) i.val (hW i)⟩
  have h : M.Good (f-0) x := hf none x hx
  rwa [sub_zero] at h

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
