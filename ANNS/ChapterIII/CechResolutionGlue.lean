module

public import ANNS.ChapterIII.CechResolutionCycles

/-! # ANNS III.2.161, (218). Lifting zeroth cycles by gluing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DolbeaultRows
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


open OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
open SheafModules.CompactMV.Intrinsic (onOpen)
variable (D : Diagram E X) {ι : Type} {O : ι → Opens X}

variable {N : SheafOfModules.{0} (Coeff X)} {a : N ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

include h in
theorem exists_aug (hu : iSup O = ⊤) (z : CechSign.C N O 0)
    (hz : d (CechSign.ab N) O 0 z = 0) :
    ∃ x : NonnegativeCohomology.cycles D.δ 0,
      CechSign.push O a 0 z = CechSign.aug (D.K.X 0) O x.val := by
  obtain ⟨s,hs⟩ := (gluing _ O hu z hz).exists
  change CechSign.aug N O s = z at hs
  subst z
  exact ⟨⟨_,aug_closed D h s⟩,CechSign.push_aug a s⟩

end ANNS.ChapterIII.DolbeaultRows
