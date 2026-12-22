module

public import ANNS.ChapterIII.BumpStrictDefiner
public import ANNS.ChapterIII.BumpTopology

/-! # ANNS III.2.158. Bumping by Stein pieces from the atlas Levi condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)
open ANNS.ChapterIII.Bumping.Support ComplexTangent Filter
open scoped Topology ContDiff
variable (a : IsComplexManifold R)

/-- The usual oriented C∞ strong pseudoconvexity hypothesis, in the
    atlas on the underlying space of the given locally ringed space.
    In particular no defining function on a neighbourhood of the
    entire boundary and no Stein chart hypothesis occur here. -/
def StronglyPseudoconvex (a : IsComplexManifold R) (U : Opens R.space) : Prop :=
  ∀ x ∈ frontier (U : Set R.space), ∃ (b : ComplexGeometry.Chart R.space)
    (ρ : ComplexTangent.H b.dim → ℝ), a.chart.atlas.Admits b ∧ x ∈ b.e.source ∧
      Defining.Defines (b.e.symm ⁻¹' frontier (U : Set R.space)) ⊤ ρ (b.e x) ∧
      (∀ᶠ y in 𝓝 x, y ∈ U ↔ ρ (b.e y) < 0) ∧
      ∀ z ∈ Hypersurface.tangent ρ (b.e x), z ≠ 0 →
        0 < (Hypersurface.form ρ (b.e x) z z).re

variable {a}

theorem StronglyPseudoconvex.local_data (b : StronglyPseudoconvex a U) :
    StrongBoundary (ThickModel.functions (example_2_31_i a)) U := by
  intro x hx
  obtain ⟨q,φ,t,y,r,e,l⟩ := b x hx
  let p := (Potentials.same_manifold a).symm.patch (t.patch y)
  let c : Coordinate (ThickModel.functions (example_2_31_i a)) := ⟨q.dim,q.e,p.pres⟩
  refine ⟨c,φ,⟨y,r,e⟩,?_⟩
  intro z hz nz
  have h := l z hz nz
  have d : ContDiffAt ℝ 2 φ (q.e x) := (Hypersurface.smooth_defines r).regularity.self_of_nhds
  rw [Hypersurface.form_real_diag d,Complex.ofReal_re] at h
  rw [Plurisubharmonic.Chain.quad_real]
  exact h

theorem StronglyPseudoconvex.defining_function (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) :
    ∃ v, StrictDefiner (ThickModel.functions (example_2_31_i a)) v U := by
  let _ := a.hausdorff
  exact b.local_data.strictify (coordinates a) k

theorem StronglyPseudoconvex.bumpable (b : StronglyPseudoconvex a U)
    (k : IsCompact (closure (U : Set R.space))) :
    Bumpable (ThickModel.functions (example_2_31_i a)) U := by
  let _ := a.hausdorff
  exact b.local_data.bumpable (coordinates a) k

/-- This version works even for critical levels of a C² potential. -/
theorem bumpable_of_strict (a : IsComplexManifold R)
    (k : IsCompact (closure (U : Set R.space))) {v : R.space → ℝ}
    (l : Support.Defines (ThickModel.functions (example_2_31_i a)) v U) :
    Bumpable (ThickModel.functions (example_2_31_i a)) U := by
  let _ := a.hausdorff
  exact l.bumpable (coordinates a) k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
