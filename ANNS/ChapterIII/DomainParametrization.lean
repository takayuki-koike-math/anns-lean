module

public import ANNS.ChapterIII.AnalyticDomainGerm

/-! # ANNS III.2.43. The theorem in terms of the ANNS notions of irreducibility and dimension -/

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

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

open Parametrization

theorem theorem_2_43 (h0 : p.val = 0)
    (hi : Branches.Irreducible (model D) p (setGerm (model D) p S))
    (hd : Dimension.ofGerm (model D) p (setGerm (model D) p S) = m) :
    ∃ (L : Change n m) (d : H m → ℂ) (q : ℕ), AnalyticAt ℂ d 0 ∧
      (∃ᶠ y in 𝓝 0, d y ≠ 0) ∧ 1 ≤ q ∧ ArbitrarilySmall (ambient S) L d q := by
  obtain ⟨ha,hp⟩ := (irreducible_iff p S).mp hi
  have hy : p.val ∈ ambient S := (image_mem p).mpr (contains hi)
  rw [dimension] at hd
  rw [h0] at ha hp hd hy
  exact Parametrization.theorem_2_43 ha hy hp hd

theorem boxes (h0 : p.val = 0)
    (hi : Branches.Irreducible (model D) p (setGerm (model D) p S))
    (hd : Dimension.ofGerm (model D) p (setGerm (model D) p S) = m) :
    ∃ (L : Change n m) (d : H m → ℂ) (q : ℕ), 1 ≤ q ∧
      ∀ W ∈ 𝓝 p, ∀ δ : ℝ, 0 < δ →
        ∃ r s, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ Subtype.val '' W ∧
          Parametrized (project L) (ambient S ∩ box L r s) (disc m r) d q := by
  obtain ⟨L,d,q,_,_,hq,h⟩ := theorem_2_43 h0 hi hd
  refine ⟨L,d,q,hq,fun W hw δ hδ ↦ h _ ?_ δ hδ⟩
  rw [← h0]
  exact D.isOpen.isOpenMap_subtypeVal.image_mem_nhds hw

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
