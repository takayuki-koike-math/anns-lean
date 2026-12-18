module

public import ANNS.ChapterIII.IdealRestrictionMap
public import ANNS.ChapterIII.ExactBySections

/-! # ANNS III.2.164. The kernel is the original defining ideal, and every section lifts locally -/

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

namespace IdealComparison

variable (J : DefiningIdeal R) (Z : Set J.base)

theorem embedding_ι : embedding J Z ≫ (above J Z).sub.ι = J.sub.ι := by
  ext V s
  rfl

theorem zero : embedding J Z ≫ project J Z = 0 := by
  ext V s
  exact Subtype.ext ((J.kernel_iff (U := V.unop) s.val).mpr s.property)

theorem epi : Epi (project J Z) := by
  apply epi_of_local
  intro U s p hp
  obtain ⟨V,j,hv,t,ht⟩ := J.section_lift (U := U) s.val hp
  let r : Sec (below J Z).asModule (J.pre V) := cut (imageModule J Z) j s
  have he : J.restriction V t = r.val := Subtype.ext (funext ht)
  have h : t ∈ (above J Z).onOpen V :=
    (restrict_mem J Z t).mp (he.symm ▸ r.property)
  exact ⟨V,j,hv,⟨t,h⟩,Subtype.ext he⟩

abbrev sequence := ShortComplex.mk (embedding J Z) (project J Z) (zero J Z)

theorem exact_middle : (sequence J Z).Exact := by
  apply exact_of_sections
  intro U s hs
  have e : J.restriction U s.val = 0 :=
    congrArg (fun t : Sec (below J Z).asModule (J.pre U) ↦ t.val) hs
  exact ⟨⟨s.val,(J.kernel_iff _).mp e⟩,rfl⟩

theorem shortExact : (sequence J Z).ShortExact := by
  have h : Mono (embedding J Z) :=
    mono_of_mono_fac (embedding_ι J Z)
  exact ShortComplex.ShortExact.mk' (exact_middle J Z) h (epi J Z)

def quotientIso : cokernel (embedding J Z) ≅ imageModule J Z :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) (shortExact J Z).gIsCokernel

end IdealComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
