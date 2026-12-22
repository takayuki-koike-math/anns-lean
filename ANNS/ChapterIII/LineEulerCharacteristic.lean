module

public import ANNS.ChapterIII.IndexEulerSequence
public import ANNS.ChapterIII.PicardExactSequence

/-! # ANNS III.2, (197). The two-term Euler characteristic of an invertible analytic sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

attribute [local instance] ANNS.ChapterII.sections_additive
abbrev Mod (R : LocRingSpC) := Modules.Mod R.space.toRingedSpace

abbrev sections (R : LocRingSpC) :=
  SheafOfModules.evaluation.{0} (structureSheaf R) (op ⊤)

abbrev first (R : LocRingSpC) :=
  Underlying.D (X:=R.space.toTopCat) (structureSheaf R) 1

variable (R)
variable {M N : Mod R}

def chi (M : Mod R) : ℤ :=
  (Scalar.dim R.scalar ((sections R).obj M) : ℤ) - Scalar.dim R.scalar ((first R).obj M)

theorem chi_iso (e : M ≅ N) : chi R M = chi R N := by
  rw [chi,chi,Scalar.dim_eq R.scalar ((sections R).mapIso e),
    Scalar.dim_eq R.scalar ((first R).mapIso e)]

def index : Picard.Classes R → ℤ :=
  Quotient.lift (s:=lineRelation R.space.toRingedSpace) (fun L => chi R L.val)
    (fun _ _ ⟨e⟩ => chi_iso R e)

theorem index_line (h : Modules.Invertible M) :
    index R (lineClass M h) = chi R M := rfl

def FinitePair (M : Mod R) : Prop :=
  Scalar.finite R.scalar ((sections R).obj M) ∧ Scalar.finite R.scalar ((first R).obj M)

theorem nonzero_of_pos (hf : FinitePair R M) (hp : 0 < chi R M) :
    ∃ s : (sections R).obj M, s ≠ 0 := by
  by_contra! he
  have ht : Subsingleton ((sections R).obj M) := ⟨fun a b => (he a).trans (he b).symm⟩
  rw [chi,(Scalar.zero_iff _ _ hf.1).mpr ht] at hp
  omega

theorem finite_of_both
    (h₀ : Scalar.finite R.scalar ((Underlying.D (X:=R.space.toTopCat) (structureSheaf R) 0).obj M))
    (h₁ : Scalar.finite R.scalar ((first R).obj M)) : FinitePair R M :=
  ⟨Scalar.finite_eq R.scalar ((sheafCohomology_zero R.space.toTopCat _ ⊤).app M) h₀,h₁⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex