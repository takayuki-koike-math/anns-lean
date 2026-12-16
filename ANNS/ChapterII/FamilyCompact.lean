module

public import ANNS.ChapterII.FamilyInclusions
public import ANNS.ChapterII.LocalDRForget
public import ANNS.ChapterII.CompactOpenSupports

/-! # ANNS II.3.70–74. The compact and relative compact cases, including zero extension. -/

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

variable (S : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

namespace Diagram
variable (D : Diagram E X)

open CompactMV

theorem compact_model (hs : (Supports.compact X).Enlarges)
    {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (q : ℕ) (x : (Hc X q).obj F) :
    D.supportComparison (Supports.compact X) hs h q x = D.compactlySupported h q x := rfl

theorem discard_model (q : ℕ) (x : D.CompactCohomology q) :
    D.toOrdinary (Supports.compact X) q x = D.forget q x := rfl

/-- Compact support in the ambient space, entirely contained in the given open set. -/
abbrev On (U : Opens X) (q : ℕ) := D.HsModel (withinOpen U) q

omit [SigmaCompactSpace X] in
theorem openInclusion (i : U ≤ V) : (withinOpen U).sets ⊆ (withinOpen V).sets :=
  fun _ h ↦ ⟨h.1,fun _ hx ↦ i (h.2 hx)⟩

omit [SigmaCompactSpace X] in
theorem openCompact (U : Opens X) : (withinOpen U).sets ⊆ (Supports.compact X).sets :=
  fun _ h ↦ h.1

def extend (i : U ≤ V) (q : ℕ) : D.On U q →ₗ[ℂ] D.On V q :=
  D.enlargeMap (openInclusion i) q

def extendTop (U : Opens X) (q : ℕ) : D.On U q →ₗ[ℂ] D.CompactCohomology q :=
  D.enlargeMap (openCompact U) q

theorem extend_comp (i : U ≤ V) (j : V ≤ W) (q : ℕ) (x : D.On U q) :
    D.extend j q (D.extend i q x) = D.extend (i.trans j) q x :=
  D.enlargeMap_comp (openInclusion i) (openInclusion j) q x

theorem extendTop_extend (i : U ≤ V) (q : ℕ) (x : D.On U q) :
    D.extendTop V q (D.extend i q x) = D.extendTop U q x :=
  D.enlargeMap_comp (openInclusion i) (openCompact V) q x

theorem extendTop_discard (U : Opens X) (q : ℕ) (x : D.On U q) :
    D.forget q (D.extendTop U q x) = D.toOrdinary (withinOpen U) q x :=
  D.enlargeMap_forget (openCompact U) q x

theorem extendTop_bijective (q : ℕ) : Function.Bijective (D.extendTop ⊤ q) := by
  let h : (Supports.compact X).sets ⊆ (withinOpen (⊤ : Opens X)).sets :=
    fun _ hx ↦ ⟨hx,fun _ _ ↦ trivial⟩
  let i := D.enlargeMap h q
  have h₁ : Function.LeftInverse i (D.extendTop ⊤ q) := by
    intro x
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  have h₂ : Function.RightInverse i (D.extendTop ⊤ q) := by
    intro x
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  exact ⟨h₁.injective,h₂.surjective⟩

end Diagram

end ANNS.ChapterII.LocalDeRham
