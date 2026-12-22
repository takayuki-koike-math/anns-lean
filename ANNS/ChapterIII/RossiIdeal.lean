module

public import ANNS.ChapterIII.RossiExceptional
public import ANNS.ChapterIII.OkaAnalyticSpace
public import ANNS.ChapterIII.SpaceVanishingIdeal
public import ANNS.ChapterIII.SteinSpaceCriterion
public import ANNS.ChapterIII.CartanSerreFinite

/-! # ANNS III.2.188. Quotients by powers of the defining ideal of the reduced set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ThickModel
open Oka.Grauert (moduleSupport)
open Oka.Grauert.IdealFamily

open scoped Topology
variable {M : SheafOfModules.{0} (structureSheaf R)}

variable (R) (A : Set R.space)

/-- The stalk of the ANNS ideal of germs vanishing on A, with the ring
    viewed in RingCat as required for modules. -/
def family : Ideals (structureSheaf R) :=
  fun p => Ideal.comap (forgetStalk R p).symm ((vanishing R A).atPoint p)

theorem family_eq (h : IsComplexSpace R) :
    family R A = Oka.Grauert.Components.along (thickening h) A := by
  funext p
  ext s
  obtain ⟨z, rfl⟩ := (forgetStalk R p).surjective s
  obtain ⟨U,hp,t,rfl⟩ := R.space.presheaf.exists_germ_eq z
  rw [family, Ideal.mem_comap, RingEquiv.symm_apply_apply, forgetStalk_germ]
  change QuotientCoherence.germAt R hp t ∈ (vanishing R A).atPoint p ↔
    Oka.Grauert.StalkRing.germ (structureSheaf R) hp t ∈ Oka.Grauert.Components.along (thickening h) A p
  rw [vanishing_germ, Oka.Grauert.Components.along_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun y =>
    forall_congr' fun hy => imp_congr_right fun _ =>
      by rw [← value_eq (⟨y,hy⟩ : U) t h]; rfl)

variable {R}

/-- F/I_A^μ F, formed as an actual cokernel in O-modules on R. -/
abbrev thickQuotient (h : IsComplexSpace R) (A : Set R.space)
    (M : SheafOfModules.{0} (structureSheaf R)) (μ : ℕ) : SheafOfModules.{0} (structureSheaf R) :=
  quotient R.scalar (power (thickening h) (family R A) μ) M

abbrev toQuotient (h : IsComplexSpace R) (A : Set R.space)
    (M : SheafOfModules.{0} (structureSheaf R)) (μ : ℕ) :=
  Oka.Grauert.IdealFamily.proj (S := structureSheaf R) R.scalar (power (thickening h) (family R A) μ) M

/-- The arrow in (223), on II.3.61 right-derived cohomology. -/
abbrev restriction (h : IsComplexSpace R) (A : Set R.space)
    (M : SheafOfModules.{0} (structureSheaf R)) (μ q : ℕ) :=
  (sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).map (toQuotient h A M μ)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Rossi


