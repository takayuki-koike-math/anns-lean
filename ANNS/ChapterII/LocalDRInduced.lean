module

public import ANNS.ChapterII.LocalDRNaturality
public import ANNS.ChapterII.LocalDRSections

/-! # ANNS II.3.65, II.3.73. Both comparison maps are induced by the same map on sections. -/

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

variable {D B : Diagram E X}

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

namespace Morphism

variable (φ : D.Morphism B)

def onSections (n : ℕ) := (φ.f n).component ⊤

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem comm_top (n : ℕ) (s : (D.P n).obj ⊤) :
    φ.onSections (n+1) (D.δ n s) = B.δ n (φ.onSections n s) :=
  (φ.comm n ⊤ s).symm

def onCompact (n : ℕ) := (D.w n).compMap (B.w n) (φ.f n)

theorem comm_compact (n : ℕ) (s : D.Compact n) :
    φ.onCompact (n+1) (D.δc n s) = B.δc n (φ.onCompact n s) :=
  Subtype.ext (φ.comm_top n s.val)

def induced (q : ℕ) : D.Cohomology q →ₗ[ℂ] B.Cohomology q :=
  NonnegativeCohomology.cohomologyMap D.δ D.sq B.δ B.sq φ.onSections φ.comm_top q

def inducedCompact (q : ℕ) : D.CompactCohomology q →ₗ[ℂ] B.CompactCohomology q :=
  NonnegativeCohomology.cohomologyMap D.δc D.sqc B.δc B.sqc φ.onCompact φ.comm_compact q

variable {A : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0} {b : A ⟶ B.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)
    (hφ : a ≫ φ.map.f 0 = b)

include hφ in
theorem ordinary_induced (q : ℕ) (x : (H X q).obj A) :
    B.ordinary k q x = φ.induced q (D.ordinary h q x) :=
  Model.natural (smooth_term_acyclic _ _ _ h) (smooth_term_acyclic _ _ _ k)
    φ.map hφ D.sq B.sq φ.onSections φ.comm_top D.globalModel B.globalModel
    (fun _ _ ↦ rfl) q x

include hφ in
theorem compact_induced (q : ℕ) (x : (Hc X q).obj A) :
    B.compactlySupported k q x = φ.inducedCompact q (D.compactlySupported h q x) :=
  Model.natural (smooth_term_compact_acyclic _ _ _ h) (smooth_term_compact_acyclic _ _ _ k)
    φ.map hφ D.sqc B.sqc φ.onCompact φ.comm_compact D.compactModel B.compactModel
    (fun _ _ ↦ rfl) q x

end Morphism
end Diagram

end ANNS.ChapterII.LocalDeRham
