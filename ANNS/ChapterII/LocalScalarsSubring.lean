module

public import ANNS.ChapterII.RestrictCoeffsMaps
public import ANNS.ChapterII.RestrictCoeffsCanonical
public import ANNS.ChapterII.LocalDRForget

/-! # ANNS II.3.65–66, II.3.73. Restriction from locally constant complex coefficients to any subring, in particular to the integers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.SubringCoeffs

open SheafModules FunctionRegularity
open scoped ContDiff Manifold
variable {M : TopCat.{0}} (B : Subring ℂ)

def inclusion (M : TopCat.{0}) : (localValues M B).sheaf ⟶ Coeff M :=
  FunctionRegularity.inclusion (localValues M B) (localValues M ⊤)
    (fun _ _ h ↦ ⟨trivial,h.2⟩)

theorem to_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] :
    inclusion B M ≫ localToSmooth 𝓘(ℝ,E) M ⊤ = localToSmooth 𝓘(ℝ,E) M B := rfl

abbrev integers (M : TopCat.{0}) : (FunctionRegularity.integers M).sheaf ⟶ Coeff M :=
  inclusion (Int.castRingHom ℂ).range M

abbrev restricted (F : SheafOfModules.{0} (Coeff M)) :=
  (Restriction.change (inclusion B M)).obj F

variable (F : SheafOfModules.{0} (Coeff M))

def ordinary (q : ℕ) : (H M q).obj F ≃+
    (sheafCohomology M (localValues M B).sheaf ⊤ q).obj (restricted B F) :=
  ((Restriction.ordinary (inclusion B M) ⊤ q).app F).toLinearEquiv.toAddEquiv

def supported (Φ : Supports M) (q : ℕ) :
    (cohomologyWithSupports (Coeff M) Φ q).obj F ≃+
    (cohomologyWithSupports (localValues M B).sheaf Φ q).obj (restricted B F) :=
  ((Restriction.comparison (inclusion B M) Φ q).app F).toLinearEquiv.toAddEquiv

variable [T2Space M]

def compact (q : ℕ) : (Hc M q).obj F ≃+
    (compactCohomology (localValues M B).sheaf q).obj (restricted B F) :=
  supported B F (Supports.compact M) q

theorem discard (q : ℕ) (x : (Hc M q).obj F) :
    ordinary B F q ((forgetSupport M q).app F x) =
      (discardH (localValues M B).sheaf (Supports.compact M) q).app (restricted B F)
        (compact B F q x) := by
  have h := ConcreteCategory.congr_hom (Restriction.forgetCompact (inclusion B M) F q) x
  exact h

end ANNS.ChapterII.LocalDeRham.SubringCoeffs
