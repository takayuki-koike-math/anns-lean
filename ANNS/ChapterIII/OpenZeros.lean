module

public import ANNS.ChapterIII.OpenProducts
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS III.2, pp. 515 and 517–518. Isolated zero equations and exact orders in the complex plane. -/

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

variable {S : Set X}

/-- Prescribe local equations up to multiplication by holomorphic units, and
require a global unit off the specified discrete set. -/
theorem prescribe_zeros (h0 : Subsingleton (M.units.H 1)) (hc : IsClosed S) (hd : IsDiscrete S)
    (p : S → X → ℂ) (hg : ∀ i,M.Good (p i) i.val)
    (hn : ∀ i,∀ᶠ x in 𝓝[≠] i.val,p i x ≠ 0) :
    ∃ f : X → ℂ,(∀ x,M.Good f x) ∧ (∀ x ∉ S,f x ≠ 0) ∧
      ∀ i : S, ∃ g : X → ℂ,M.Good g i.val ∧ g i.val ≠ 0 ∧ f =ᶠ[𝓝 i.val] p i * g := by
  obtain ⟨W,hW,he,hu⟩ := near_points (q:=fun i x => M.Good (p i) x ∧ p i x ≠ 0) hd
    (fun i => ((hg i).near.filter_mono nhdsWithin_le_nhds).and (hn i))
  let P : Option S → X → ℂ := fun i => i.elim 1 p
  have h : Equations M (patch hc W) P := by
    constructor
    · intro i x hx
      cases i with
      | none => exact analyticAt_const
      | some i =>
        by_cases h : x = i.val
        · subst x; exact hg i
        exact (hu i x hx h).1
    intro i j x hi hj hh
    have hns := distinct hc he hh hi hj
    cases i with
    | none => exact one_ne_zero
    | some i => exact (hu i x hi (fun e => hns (mem_of_eq_of_mem e i.property))).2
  obtain ⟨f,hf,hs⟩ := h.glue (cover hc hW) h0
  refine ⟨f,hf,fun x hx => ?_,fun i => ?_⟩
  · obtain ⟨g,hg',he'⟩ := hs none
    rw [he' x hx]
    exact mul_ne_zero one_ne_zero (hg'.nz x hx)
  obtain ⟨g,hg',he'⟩ := hs (some i)
  exact ⟨g,hg'.hol _ (hW i),hg'.nz _ (hW i),
    (W i).isOpen.eventually_mem (hW i) |>.mono fun y hy => he' y hy⟩

open Atlas

theorem plane_zeros_of_vanishing (h0 : Subsingleton (line.units.H 1)) {S : Set ℂ}
    (hc : IsClosed S) (hd : IsDiscrete S) (n : S → ℕ) (hn : ∀ i,0 < n i) :
    ∃ f : ℂ → ℂ,Differentiable ℂ f ∧ (∀ z,f z = 0 ↔ z ∈ S) ∧
      ∀ i : S,analyticOrderAt f i.val = n i := by
  let p (i : S) := fun z : ℂ => (z-i.val)^(n i)
  have hg (i : S) : line.Good (p i) i.val :=
    line_good.mpr ((analyticAt_id.sub analyticAt_const).pow _)
  have he (i : S) : ∀ᶠ x in 𝓝[≠] i.val,p i x ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun _ h => pow_ne_zero _ (sub_ne_zero.mpr h)
  obtain ⟨f,hf,ho,ha⟩ := prescribe_zeros h0 hc hd p hg he
  refine ⟨f,fun z => (line_good.mp (hf z)).differentiableAt,fun z =>
    ⟨fun h => Classical.byContradiction fun hx => ho _ hx h,fun hz => ?_⟩,fun i => ?_⟩
  · let i : S := ⟨z,hz⟩
    obtain ⟨g,_,_,he'⟩ := ha i
    change f i.val = 0
    simp only [he'.eq_of_nhds,Pi.mul_apply,p,sub_self,zero_pow (hn i).ne',zero_mul]
  obtain ⟨g,hg',hn',he'⟩ := ha i
  exact (line_good.mp (hf i.val)).analyticOrderAt_eq_natCast.mpr
    ⟨g,line_good.mp hg',hn',he'⟩

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
