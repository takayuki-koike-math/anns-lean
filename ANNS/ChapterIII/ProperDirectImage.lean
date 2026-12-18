module

public import ANNS.ChapterIII.ThickMorphism
public import ANNS.ChapterIII.ReductionAtlas
public import Oka.GrauertTheorem

/-! # ANNS III.2.169. Grauert for the ANNS category and direct image functor of II.3.99 -/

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

open ThickModel
open scoped Oka.Transfer

variable (f : R ⟶ T)

scoped instance additive_direct : (Modules.direct (ringed f)).Additive :=
  Oka.Transfer.direct_additive (Modules.mapRing (ringed f))

/-- All degrees, including degree zero. No assumptions of reducedness or flatness. -/
theorem theorem_2_169 (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : IsProperMap f.val.base) {M : SheafOfModules.{0} (structureSheaf R)}
    (hm : Coherent M) (q : ℕ) :
    Coherent (((Modules.direct (ringed f)).rightDerived q).obj M) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let := kT.hausdorff
  let := kT.countable
  let := remark_2_30 kT
  exact (coherent_iff_oka _).mpr (Oka.Grauert.grauert (lift h kT f)
    (atlas h) (atlas kT) hf ((coherent_iff_oka M).mp hm) q)

theorem coherent_direct (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : IsProperMap f.val.base) {M : SheafOfModules.{0} (structureSheaf R)}
    (hm : Coherent M) : Coherent ((Modules.direct (ringed f)).obj M) := by
  apply (coherent_iff_oka _).mpr
  exact Oka.Transfer.coherent_via_iso (Oka.Grauert.zeroth (Modules.mapRing (ringed f)) M).symm
    ((coherent_iff_oka _).mp (theorem_2_169 f h kT hf hm 0))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
