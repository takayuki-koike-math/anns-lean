module

public import ANNS.ChapterII.FaceNeighborhoodTower
public import ANNS.ChapterII.CompactFrechetTransport
public import ANNS.ChapterII.CompactFrechetIso

/-! # ANNS II.3.118. Apply the comparison simultaneously in all degrees and to all rigid coefficient sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}


open FrechetCech FrechetCech.Sequence

variable (D : Tower Z) (hr : Rigid F)

theorem Tower.comparison [SectionSpaces F] (hZ : IsCompact Z) (q : ℕ) :
    Function.Bijective (toCenter (D.stages T hr) (D.smaller T hr) q) := by
  have := metric T
  exact center_bijective _ _ _ hZ (D.cover_cofinal T hr)

include T in
theorem comparison_all (hZ : IsCompact Z) :
    ∃ D : Tower Z, Antitone (fun n ↦ (D.P n).area) ∧
      (∀ V : Opens X, Z ⊆ (V : Set X) → ∃ n, (D.P n).area ≤ V) ∧
      ∀ (F : AbSheaf X) (hr : Rigid F) [SectionSpaces F] (q : ℕ),
        Function.Bijective (toCenter (D.stages T hr) (D.smaller T hr) q) := by
  obtain ⟨P⟩ := tower_exists T hZ
  exact ⟨P,P.antitone,fun _ hv ↦ P.small hv,fun _ h _ ↦ P.comparison T h hZ⟩

namespace WithRetracts
variable (A : WithRetracts Z)

theorem decreasing (n : ℕ) : closure (A.V (n+1) : Set X) ⊆ (A.V n : Set X) :=
  (closure_mono (show (A.V (n+1) : Set X) ⊆ ((A.P (n+1)).area : Set X)
    from A.upper _)).trans (A.lower n)

theorem compact (n : ℕ) : IsCompact (closure (A.V n : Set X)) :=
  (A.P n).compact_area.of_isClosed_subset isClosed_closure (closure_mono (A.upper _))

theorem basis : (𝓝ˢ Z).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (A.V n : Set X)) := by
  constructor
  intro W
  constructor
  · intro hw
    obtain ⟨U,hu,hz,hs⟩ := mem_nhdsSet_iff_exists.mp hw
    obtain ⟨n,hn⟩ := A.small (W := ⟨U,hu⟩) hz
    exact ⟨n,trivial,fun _ hx ↦ hs (hn (A.upper n hx))⟩
  · rintro ⟨n,_,hn⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨_,(A.V n).isOpen,(A.retract n).subset,hn⟩

end WithRetracts

end ANNS.ChapterII.FaceNeighborhood
