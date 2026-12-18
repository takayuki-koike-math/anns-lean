module

public import ANNS.ChapterIII.RegularSheetPoint
public import ANNS.ChapterIII.GoodSlice
public import ANNS.ChapterIII.ConnectedBasis

/-! # ANNS III.2.44. The regular part contains connected dense pieces of the correct dimension -/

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

open SmoothLocus Parametrization

theorem regular_slice (hi : Branches.Irreducible (model D) p (setGerm (model D) p S))
    (hd : Dimension.ofGerm (model D) p (setGerm (model D) p S) = m)
    (hy : Branches.Analytic (model D) p (setGerm (model D) p Y))
    (hn : ¬ setGerm (model D) p S ≤ setGerm (model D) p Y) :
    ConnectedBasis S p {z | z ∉ Y ∧ At (model D) S z m} := by
  obtain ⟨ha,hp⟩ := (irreducible_iff p S).mp hi
  have hz := (image_mem p (S := S)).mpr (contains hi)
  have hY := (analytic_iff p Y).mp hy
  rw [dimension] at hd
  have hn' : ¬ ∀ᶠ z in 𝓝 p.val, z ∈ ambient S → z ∈ ambient Y := by
    intro he
    apply hn
    exact ((eventually_ambient p).mp he).mono
      fun w hw hS ↦ (image_mem w).mp (hw ((image_mem w).mpr hS))
  let G : Set (H n) := {z | z ∉ ambient Y ∧ At (plain n).object (ambient S) z m}
  have hh : ConnectedBasis (ambient S) p.val G := by
    intro N hN
    obtain ⟨U,C,f,ho,hz',hu,hc,he,hcl,h⟩ := connected_slice ha hz hp hd hY hn' hN
    exact ⟨U,C,ho,hz',hu,hc,he,hcl,fun y hcy ↦ ⟨(h y hcy).1,sheet_at (h y hcy).2⟩⟩
  exact ConnectedBasis.pull (f := (Subtype.val : D → H n)) .subtypeVal hh
    (fun z _ hg ↦ ⟨mt (image_mem z).mpr hg.1,(at_ambient _ _).mp hg.2⟩)

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
