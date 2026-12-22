module

public import ANNS.ChapterIII.LinearLocalSections

/-! # ANNS III.2.78. Germwise complex-linear conditions with their actual sheaves of sections. -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {M : Type} [AddCommGroup M] [Module ℂ M]

structure GermCondition (X : TopCat.{0}) (M : Type) [AddCommGroup M] [Module ℂ M] where
  holds : (X → M) → X → Prop
  congr : ∀ {f g x}, holds f x → f =ᶠ[𝓝 x] g → holds g x
  zero : ∀ x, holds 0 x
  add : ∀ {f g x}, holds f x → holds g x → holds (f+g) x
  smul : ∀ {f x}, ∀ c : ℂ, holds f x → holds (c • f) x

namespace GermCondition

variable {U V : Opens X} (P : GermCondition X M)

def extZero {U : Opens X} (f : U → M) (x : X) : M := if h : x ∈ U then f ⟨x,h⟩ else 0

omit [Module ℂ M] in
theorem extZero_eq (f : U → M) (x : U) : extZero f x = f x := dite_eq_left x.property

def isSection {U : Opens X} (f : U → M) : Prop := ∀ x ∈ U, P.holds (extZero f) x

theorem section_iff {f : U → M} {g : X → M} (he : ∀ x : U, g x = f x) :
    P.isSection f ↔ ∀ x ∈ U, P.holds g x := by
  have h : ∀ x ∈ U, extZero f =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    exact (extZero_eq f ⟨z,hz⟩).trans (he ⟨z,hz⟩).symm
  exact ⟨fun hf x hx ↦ P.congr (hf x hx) (h x hx),fun hg x hx ↦ P.congr (hg x hx) (h x hx).symm⟩

def functions : LinearLocal X M where
  pred := P.isSection
  zero_mem U := (P.section_iff (g := 0) (fun _ ↦ rfl)).mpr (fun x _ ↦ P.zero x)
  add_mem := by
    intro U f g hf hg
    apply (P.section_iff (g := extZero f + extZero g)
      (fun x ↦ congrArg₂ (· + ·) (extZero_eq f x) (extZero_eq g x))).mpr
    exact fun x hx ↦ P.add (hf x hx) (hg x hx)
  neg_mem := by
    intro U f hf
    apply (P.section_iff (g := -extZero f)
      (fun x ↦ congrArg Neg.neg (extZero_eq f x))).mpr
    exact fun x hx ↦ by simpa only [neg_one_smul] using P.smul (-1) (hf x hx)
  smul_mem := by
    intro U f c hf
    apply (P.section_iff (g := c • extZero f)
      (fun x ↦ congrArg (c • ·) (extZero_eq f x))).mpr
    exact fun x hx ↦ P.smul c (hf x hx)
  res := by
    intro U V e f hf
    exact (P.section_iff (g := extZero f) (fun x ↦ extZero_eq f (e x))).mpr
      (fun x hx ↦ hf x (e.le hx))
  locality := by
    intro U f h x hx
    obtain ⟨V,hxV,e,k⟩ := h ⟨x,hx⟩
    exact (P.section_iff (g := extZero f) (fun y ↦ extZero_eq f (e y))).mp k x hxV

end GermCondition

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
