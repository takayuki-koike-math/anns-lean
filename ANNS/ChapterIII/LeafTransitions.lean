module

public import ANNS.ChapterIII.ImmersionTests
public import ANNS.ChapterIII.LeafHolomorphicGraph

/-! # ANNS III.2.10(iii). Vary both the ambient chart and the projection -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

/-- Charts on the leaf are partial homeomorphisms for the given leaf topology.
Only the chart domain is required to project in the prescribed way. -/
structure LeafChart (A : Atlas X) (ι : L → X) (n m : ℕ) where
  ambient : OpenPartialHomeomorph X (H n)
  admitted : A.Admits ⟨n,ambient⟩
  P : H n →L[ℂ] H m
  s : OpenPartialHomeomorph L (H m)
  into : MapsTo ι s.source ambient.source
  projects : EqOn (P ∘ ambient ∘ ι) s s.source
  analytic : AnalyticOnNhd ℂ (ambient ∘ ι ∘ s.symm) s.target

namespace LeafChart

variable (a b : LeafChart A ι n m)

abbrev inner : Chart L := ⟨m,a.s⟩

abbrev outer : Chart X := ⟨n,a.ambient⟩

theorem projection : EqOn (a.P ∘ a.inner.coord a.outer ι) id a.s.target := by
  intro z hz
  exact (a.projects (a.s.map_target hz)).trans (a.s.right_inv hz)

theorem inclusion (hi : Continuous ι) (hp : p ∈ a.s.source) :
    Chart.RegularAt a.inner a.outer ι p :=
  ⟨hi.continuousAt,a.analytic _ (a.s.map_source hp)⟩

theorem injective (hp : p ∈ a.s.source) : Injective (a.inner.deriv a.outer ι p) := by
  have ht : a.P ∘ a.inner.coord a.outer ι =ᶠ[𝓝 (a.s p)] id :=
    (a.s.open_target.eventually_mem (a.s.map_source hp)).mono fun _ hz ↦ a.projection hz
  have hd := (a.P.hasFDerivAt.comp (a.s p)
    (a.analytic _ (a.s.map_source hp)).differentiableAt.hasFDerivAt).fderiv
  have he : fderiv ℂ (a.P ∘ a.inner.coord a.outer ι) (a.s p) =
      a.P.comp (a.inner.deriv a.outer ι p) := hd
  rw [ht.fderiv_eq,fderiv_id] at he
  exact (show LeftInverse a.P (a.inner.deriv a.outer ι p) from
    fun v ↦ DFunLike.congr_fun he.symm v).injective

theorem transition (hi : Continuous ι) (ha : p ∈ a.s.source) (hb : p ∈ b.s.source) :
    Chart.RegularAt a.inner b.inner id p := by
  have ht : Chart.RegularAt a.inner b.outer ι p :=
    (a.admitted.transition b.admitted (a.into ha) (b.into hb)).comp
      (a.inclusion hi ha) ha (a.into ha)
  refine ⟨continuousAt_id,((b.P.analyticAt _).comp ht.2).congr ?_⟩
  exact ((a.s.tendsto_symm ha).eventually (b.s.open_source.eventually_mem hb)).mono
    fun _ hz ↦ b.projects hz

end LeafChart

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
