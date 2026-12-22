module

public import ANNS.ChapterIII.CrossingJump

/-! # ANNS III.2.94. The bounded jump does not admit even a local plurisubharmonic extension at the node. -/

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

namespace Crossing

open Node NodeBranches Plurisubharmonic.Poles

theorem no_germ {v : J.object.space → WithBot ℝ} (hv : PshAt (base space) v origin)
    (he : ∀ᶠ y in 𝓝 (origin : J.object.space), y ≠ origin → v y = jump y) : False := by
  have ht : 1 ≤ v origin := by
    by_contra! hn
    obtain ⟨z,⟨hz,hz'⟩,hne,hj⟩ := (both (he.and (PshAt.upper hv 1 hn))).2
    exact hz'.ne ((hz hne).trans hj)
  have hm : IsLocalMax v origin := by
    filter_upwards [he] with y hy
    by_cases h : y = origin
    · exact (congrArg v h).le
    exact (hy h).le.trans ((jump_bounded _).2.trans ht)
  obtain ⟨z,⟨hz,hz'⟩,hne,hj⟩ := (both (he.and (lemma_2_90_germ hv hm))).1
  exact (not_le_of_gt (by norm_num : (0 : WithBot ℝ) < 1))
    (ht.trans_eq (hz'.symm.trans ((hz hne).trans hj)))

theorem no_extension : ¬ ∃ v, PshOn (base space) v univ ∧ EqOn v jump {origin}ᶜ :=
  fun ⟨_,hv,he⟩ ↦ no_germ (hv origin trivial) (Eventually.of_forall fun _ h ↦ he h)

theorem counterexample_2_94 :
    Reduced J.object ∧ SingularAt J.object origin ∧ PshOn (base space) logNorm univ ∧
      {x | logNorm x = ⊥} = {origin} ∧ PshOn (base space) jump {origin}ᶜ ∧
      (∀ x, 0 ≤ jump x ∧ jump x ≤ 1) ∧
      ¬ ∃ v, PshOn (base space) v univ ∧ EqOn v jump {origin}ᶜ :=
  ⟨Node.reduced,Node.singular,log_psh,Set.ext only_pole,jump_psh,jump_bounded,no_extension⟩

end Crossing

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
