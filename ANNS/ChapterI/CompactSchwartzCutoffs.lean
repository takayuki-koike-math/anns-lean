module

public import ANNS.ChapterI.LocalL2Extension
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Compact smooth cutoffs for local regularity

For a compact subset of an open Euclidean set, mathlib's smooth Urysohn
lemma constructs a complex Schwartz function equal to one near that compact
set, with compact support inside the open set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped SchwartzMap ContDiff Manifold

namespace ANNS.CompactSchwartzCutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ a : 𝓢(E,ℂ),HasCompactSupport (a : E → ℂ) ∧ tsupport (a : E → ℂ) ⊆ U ∧
      ∀ᶠ x in 𝓝ˢ K,a x=1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨b,hb1,hb0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hK.isClosed hKL (n := ⊤)
  let c : E → ℂ := fun x ↦ (b x : ℂ)
  have hc : ContDiff ℝ ∞ c :=
    Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp b.contMDiff)
  have hs : tsupport c ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hxL
    exact hx (by simp [c,hb0 x hxL])
  have hk : HasCompactSupport c := hL.of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨hk.toSchwartzMap hc,hk,hs.trans hLU,?_⟩
  filter_upwards [hb1] with x hx
  change (b x : ℂ)=1
  simp only [hx,Complex.ofReal_one]

end ANNS.CompactSchwartzCutoffs
