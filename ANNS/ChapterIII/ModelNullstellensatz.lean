module

public import ANNS.ChapterIII.TransportRadical

/-! # ANNS III.2.37. Rückert on an arbitrary open domain, using Oka.Nullstellensatz.radical_iff -/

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

open QuotientCoherence

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

def atPointValue (R : LocRingSpC) (x : R.space) : Sections R.space ⊤ →+* ℂ :=
  R.value (U := ⊤) ⟨x,trivial⟩

theorem model_radical (D : Opens (H n)) (s : Fin m → Sections (model D).space ⊤)
    (t : Sections (model D).space ⊤) (x : D)
    (h : ∀ᶠ y in 𝓝 x, (∀ k, atPointValue (model D) y (s k) = 0) →
      atPointValue (model D) y t = 0) :
    globalGerm (model D) x t ∈
      (Ideal.span (Set.range fun k ↦ globalGerm (model D) x (s k))).radical := by
  let f := fun k ↦ representative D (s k)
  have hf : ∀ k, AnalyticAt ℂ (f k) x.val := fun k ↦ representative_analytic D _ x
  have he : ∀ᶠ z in 𝓝 x.val, (∀ k, f k z = 0) → representative D t z = 0 := by
    rw [← D.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x]
    refine (eventually_map.mpr ?_)
    filter_upwards [h] with y hy h0
    rw [representative_value]
    exact hy fun k ↦ (representative_value D (s k) y).symm.trans (h0 k)
  have ht := (Oka.Nullstellensatz.radical_iff f hf (representative_analytic D t x)).mpr he
  rw [← representative_germ D t x] at ht
  exact (equiv_power (center x) (fun k ↦ representative_germ D (s k) x)).mp ht

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
