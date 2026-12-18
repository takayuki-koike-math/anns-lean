module

public import ANNS.ChapterIII.SingularQuotient
public import ANNS.ChapterIII.AnalyticNilSupport

/-! # ANNS III.2.52. Analyticity of the singular locus on all complex spaces -/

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

namespace SingularLocus

open Reduction DefiningIdeal Components

open Branches LocRingSpC

theorem open_test {Z : Set T.space} (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Analytic R x (setGerm R x (i.val.base ⁻¹' Z))) :
    Analytic T (i.val.base x) (setGerm T (i.val.base x) Z) := by
  obtain ⟨V,hx,m,s,hs⟩ := equations_iff.mp h
  refine equations_iff.mpr ⟨imageOpen i V,⟨x,hx,rfl⟩,m,fun k ↦ LocRingSpC.extend i V (s k),?_⟩
  rintro ⟨_,y,hy,rfl⟩
  exact (hs ⟨y,hy⟩).trans (forall_congr' fun k ↦ iff_of_eq (congrArg (· = 0)
    (LocRingSpC.value_extend i V (s k) ⟨y,hy⟩).symm))

theorem preimage_open (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val] :
    i.val.base ⁻¹' singular T = singular R := by
  ext p
  exact not_congr (exists_congr fun _ ↦ ModeledAt.open_iff i)

theorem analytic (h : IsComplexSpace R) : AnalyticSubset R (singular R) := by
  apply analytic_all.mpr
  intro x
  let P := h.patch x
  have ha := quotient P.ideal P.coherent.1
  have hp : Analytic P.ideal.object P.center
      (setGerm P.ideal.object P.center (P.i.val.base ⁻¹' singular R)) := by
    rw [preimage_open]
    exact analytic_germ ha P.center
  have hu := open_test P.i hp
  rwa [P.atCenter] at hu

/-- The alternative via the reduction and the support of its coherent kernel. -/
theorem analytic_via_reduction (h : IsComplexSpace R) : AnalyticSubset R (singular R) :=
  of_reduction h (analytic (complex h))

end SingularLocus

theorem theorem_2_52 (h : IsComplexSpace R) :
    IsClosed (Reduction.singular R) ∧ AnalyticSubset R (Reduction.singular R) ∧
      (Reduced R → Dense (Reduction.regular R)) :=
  ⟨Reduction.singular_closed R,SingularLocus.analytic h,SingularLocus.dense h⟩


end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
