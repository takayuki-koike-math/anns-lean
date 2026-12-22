module

public import ANNS.ChapterIII.PshSpaceMaximum
public import ANNS.ChapterIII.PshManifoldAgreement

/-! # ANNS III.2.90–91. Local maximum and compact constancy for non-reduced spaces. The argument uses III.2.43 and does not require III.2.72 or III.2.88. -/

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

theorem lemma_2_90_germ (hu : PshAt (base h) u x) (hm : IsLocalMax u x) :
    ∀ᶠ y in 𝓝 x,u y = u x :=
  PshAt.local_maximum hu hm

theorem lemma_2_90 (hu : PshOn (base h) u univ) (hm : IsLocalMax u x) :
    ∃ W : Opens R.space,x ∈ W ∧ ∀ y ∈ W,u y = u x := by
  obtain ⟨S,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp (lemma_2_90_germ (hu x trivial) hm)
  exact ⟨⟨S,ho⟩,hx,fun _ hy ↦ hs hy⟩

theorem lemma_2_91 [CompactSpace R.space] [ConnectedSpace R.space]
    (hu : PshOn (base h) u univ) :
    ∃ M : WithBot ℝ,∀ y,u y = M :=
  PshOn.compact_constant hu

theorem constant_real [CompactSpace R.space] [ConnectedSpace R.space]
    (hg : PshOn (base h) (Plane.ofReal g) univ) :
    ∃ c : ℝ,∀ y,g y = c := by
  obtain ⟨_,he⟩ := lemma_2_91 hg
  obtain ⟨p⟩ := (inferInstance : Nonempty R.space)
  exact ⟨g p,fun y ↦ WithBot.coe_eq_coe.mp ((he y).trans (he p).symm)⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
