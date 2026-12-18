module

public import ANNS.ChapterIII.SubspaceMap
public import ANNS.ChapterIII.LocalSectionPull

/-! # ANNS III.2.36. Adding a second tuple of equations imposes exactly the two vanishing conditions -/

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

namespace IteratedQuotient

open LocalCoordinates

variable {S : LocRingSpC}

abbrev equations (s : Fin n → Sections R.space ⊤) : DefiningIdeal R :=
  DefiningIdeal.generated (R := R) s

theorem kills (u : T ⟶ R) (s : Fin n → Sections R.space ⊤) :
    (equations (R := R) s).Vanishes u ↔ ∀ k, pull u (s k) = 0 := by
  rw [equations,DefiningIdeal.vanishes_generated]
  constructor
  · intro h k
    apply TopCat.Presheaf.section_ext T.space.sheaf ⊤
    intro p _
    exact (local_global u p (s k)).symm.trans
      ((h p k).trans (map_zero (globalGerm T p)).symm)
  intro h p k
  exact (local_global u p (s k)).trans ((congrArg (globalGerm T p) (h k)).trans (map_zero _))

variable (g : Fin n → Sections R.space ⊤) (f : Fin m → Sections R.space ⊤)

def joint : DefiningIdeal R := equations (R := R) (Fin.append g f)

theorem joint_coherent (h : CoherentRing (structureSheaf R)) : (joint (R := R) g f).IsCoherent :=
  DefiningIdeal.generated_coherent _ h

theorem joint_iff (u : T ⟶ R) : (joint g f).Vanishes u ↔
    (equations g).Vanishes u ∧ ∀ i, pull u (f i) = 0 := by
  rw [joint,kills,kills]
  constructor
  · exact fun h ↦ ⟨fun k ↦ by simpa only [Fin.append_left] using h (Fin.castAdd m k),
      fun k ↦ by simpa only [Fin.append_right] using h (Fin.natAdd n k)⟩
  rintro ⟨hg,hf⟩ k
  refine Fin.addCases ?_ ?_ k
  · intro i
    rw [Fin.append_left]
    exact hg i
  intro i
  rw [Fin.append_right]
  exact hf i

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
