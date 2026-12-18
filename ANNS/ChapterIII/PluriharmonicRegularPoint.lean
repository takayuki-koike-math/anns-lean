module

public import ANNS.ChapterIII.PluriharmonicExtension
public import ANNS.ChapterIII.DiskCriterionSmooth

/-! # ANNS III.2.92. The assertion holds at every smooth point of the reduction. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open Hypersurface

theorem ph_manifold (hm : IsComplexManifold R)
    (hp : PshAt (base (example_2_31_i hm)) (Plane.ofReal g) x)
    (hn : PshAt (base (example_2_31_i hm)) (Plane.ofReal (-g)) x) :
    Extends (base (example_2_31_i hm)) ph g x := by
  let e := same_manifold hm
  let a := hm.chart.atlas
  obtain ⟨D,ho,hx,hd⟩ := Atlas.oka_psh_at.mp (e.iff_at.mp hp)
  obtain ⟨T,ht,hy,hq⟩ := Atlas.oka_psh_at.mp (e.iff_at.mp hn)
  apply e.iff_at.mpr
  apply (a.admits_chart x).germ_back (a.mem x) (ho.inter ht) ⟨hx,hy⟩
  exact (Mollifier.lemma_2_84 (f := g ∘ (a.chart x).e.symm) (ho.inter ht)).mpr
    ⟨hd.mono inter_subset_left,hq.mono inter_subset_right⟩

theorem ph_regular (hr : Reduced R) (hx : NonSingularAt R x)
    (hp : PshAt (base h) (Plane.ofReal g) x) (hn : PshAt (base h) (Plane.ofReal (-g)) x) :
    Extends (base h) ph g x := by
  obtain ⟨_,ht'⟩ := hx
  obtain ⟨a,_⟩ := ht'.patch
  have hm := example_2_3_domain a.V
  have hh := example_2_31_i hm
  have ha := ph_manifold (R := model a.V) hm (x := a.center) (g := g ∘ a.i.val.base)
    (pull_at hh stable_ps a.i (w := Plane.ofReal g) (ht := h) (by rwa [a.atCenter]))
    (pull_at hh stable_ps a.i (w := Plane.ofReal (-g)) (ht := h) (by rwa [a.atCenter]))
  have hb := open_push h hr a.i a.center (P := ph) (v := g) ha
  rwa [a.atCenter] at hb

theorem closed_ph (h : IsComplexSpace R) :
    Extends (base h) ph g x ↔
      ∃ (a : Space.Patch (red h) ((topology R).symm x)) (Ω : Set (H a.dim))
        (f : H a.dim → ℝ), IsOpen Ω ∧ a.ClosedIn Ω ∧ Pluriharmonic.On Ω (lift f) ∧
          EqOn (g ∘ topology R) (f ∘ a.j) a.base :=
  (on_reduction h).trans (closed_iff restrict_ph)

theorem smooth_reduction_point
    (hx : NonSingularAt (object R) ((topology R).symm x)) :
    Extends (base h) ph g x ↔ PshAt (base h) (Plane.ofReal g) x ∧
      PshAt (base h) (Plane.ofReal (-g)) x := by
  refine ⟨ph_both,fun ⟨hp,hn⟩ ↦ (on_reduction h).mpr ?_⟩
  have e := same_reduced (complex h) (reduced R)
  exact e.iff_at.mp (ph_regular (g := g ∘ topology R) (reduced R) hx
    (e.iff_at.mpr ((on_reduction h).mp hp)) (e.iff_at.mpr ((on_reduction h).mp hn)))

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
