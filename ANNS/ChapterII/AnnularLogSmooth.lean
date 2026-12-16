module

public import ANNS.ChapterII.LogFormRepresentative
public import ANNS.ChapterII.AnnulusBoundaryFunctions

/-! # ANNS Exercise II.2, Appendix p.885. A holomorphic unit on the annulus as a smooth function on the underlying manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.AnnularExponential

open scoped Manifold ContDiff Topology
open ANNS.LineClass ANNS.AlgebraicTopology Bundle
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

abbrev region : Opens ℂ := ⟨domain,open_domain⟩
abbrev plane := TopCat.of region

theorem sigma_plane : SigmaCompactSpace plane := by
  let : LocallyCompactSpace plane := ChartedSpace.locallyCompactSpace ℂ plane
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

attribute [local instance] sigma_plane

def centers : SmoothBundle.AdaptedCenters (E := ℂ) (Fin 1 → ℂ) (Trivial plane (Fin 1 → ℂ)) :=
  (SmoothBundle.nonempty_adaptedCenters (E := ℂ) (Fin 1 → ℂ) (Trivial plane (Fin 1 → ℂ))).some

open Classical in
def extendUnit (f : HU) (z : ℂ) : ℂ :=
  if h : z ∈ domain then (holomorphicMap f ⟨z,h⟩).val else 0

theorem extendUnit_eq (f : HU) (x : plane) :
    extendUnit f x.val = (holomorphicMap f x).val := dite_eq_left x.property

theorem extendUnit_holomorphic (f : HU) : DifferentiableOn ℂ (extendUnit f) domain := by
  intro z hz
  let x : (⊤ : Opens base) := ⟨⟨z,hz⟩,trivial⟩
  obtain ⟨V,hx,i,g,hg⟩ := f.property x
  have hv : IsOpen (Subtype.val '' (V : Set domain)) :=
    open_domain.isOpenMap_subtypeVal _ V.isOpen
  have hd : DifferentiableAt ℂ g z := (hg ⟨x.val,hx⟩).1
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds (show z ∈ Subtype.val '' (V : Set domain) from ⟨x.val,hx,rfl⟩)]
    with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  exact (extendUnit_eq f y).trans (hg ⟨y,hy⟩).2.symm

theorem unit_smooth (f : HU) : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
    (fun x : plane ↦ (holomorphicMap f x).val) := by
  have h : ContDiffOn ℝ ∞ (extendUnit f) domain :=
    ((extendUnit_holomorphic f).contDiffOn open_domain).restrict_scalars ℝ
  have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun x : plane ↦ extendUnit f x.val) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
      (h.contDiffAt (open_domain.mem_nhds x.property)))
  exact (congrArg (fun k : plane → ℂ ↦ ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ k)
    (funext (extendUnit_eq f))).mp hs

end ANNS.ChapterII.AnnularExponential
