module

public import ANNS.ChapterII.LocalDRModel

/-! # ANNS II.3.65, II.3.73. Global and compactly supported cohomology computed by native representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram

variable (D : Diagram E X)

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

def δ (n : ℕ) := (D.d n).component ⊤

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem sq (n : ℕ) (x : (D.P n).obj ⊤) : D.δ (n+1) (D.δ n x) = 0 :=
  D.square n ⊤ x

def globalModel : D.Model (Γ X) D.δ where
  e n := (D.w n).globalEquiv
  comm _ _ := rfl

abbrev Compact (n : ℕ) := (D.w n).compact

def δc (n : ℕ) := (D.w n).compMap (D.w (n+1)) (D.d n)

theorem sqc (n : ℕ) (x : D.Compact n) : D.δc (n+1) (D.δc n x) = 0 :=
  Subtype.ext (D.square n ⊤ x.val)

def compactModel : D.Model (Γc X) D.δc where
  e n := (D.w n).compactEquiv
  comm _ _ := rfl

abbrev Cohomology (q : ℕ) := NonnegativeCohomology.Cohomology D.δ D.sq q
abbrev CompactCohomology (q : ℕ) := NonnegativeCohomology.Cohomology D.δc D.sqc q

variable {A : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

include h in
def ordinary (q : ℕ) : (H X q).obj A ≃ₗ[ℂ] D.Cohomology q :=
  D.globalModel.compare D.sq (smooth_term_acyclic 𝓘(ℝ,E) X ⊤ h) q

include h in
def compactlySupported (q : ℕ) : (Hc X q).obj A ≃ₗ[ℂ] D.CompactCohomology q :=
  D.compactModel.compare D.sqc (smooth_term_compact_acyclic 𝓘(ℝ,E) X ⊤ h) q

end Diagram

end ANNS.ChapterII.LocalDeRham
