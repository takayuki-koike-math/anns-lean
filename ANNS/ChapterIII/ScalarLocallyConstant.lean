module

public import ANNS.ChapterIII.SectionModulusPeak

/-! # ANNS III.2.130. Realising locally constant scalars as genuine sections, including nilpotents -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open SpaceBundle.Flat (constant eval_constant)

def ScalarGerms (R : LocRingSpC) {U : Opens R.space} (s : Sections R.space U)
    (f : U → ℂ) : Prop := ∀ x : U, germAt R x.property s =
      germAt R (show x.val ∈ (⊤ : Opens R.space) from trivial) (R.scalar (f x))

theorem scalar_ext {f : U → ℂ} {s t : Sections R.space U}
    (hs : ScalarGerms R s f) (ht : ScalarGerms R t f) : s = t := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  exact (hs ⟨p,hp⟩).trans (ht ⟨p,hp⟩).symm

theorem scalar_section {f : U → ℂ} (hf : IsLocallyConstant f) :
    ∃ s : Sections R.space U, ScalarGerms R s f := by
  have h := (constant_iff f).mpr hf
  rw [example_3_54_sections] at h
  choose V hv i he using h
  let a (x : U) := constant R (V x) (f x)
  have hc : TopCat.Presheaf.IsCompatible R.space.presheaf V a := by
    intro p q
    apply TopCat.Presheaf.section_ext R.space.sheaf (V p ⊓ V q)
    intro z hz
    have h₁ : f p = f ⟨z,(i p).le hz.1⟩ := he p ⟨p,hv p⟩ ⟨z,hz.1⟩
    have h₂ : f q = f ⟨z,(i p).le hz.1⟩ := he q ⟨q,hv q⟩ ⟨z,hz.2⟩
    exact (germAt_res inf_le_left hz (a p)).trans
      ((germAt_res le_top hz.1 (R.scalar (f p))).trans
        ((congrArg (fun b ↦ germAt R (show z ∈ (⊤ : Opens R.space) from trivial) (R.scalar b))
          (h₁.trans h₂.symm)).trans
          ((germAt_res le_top hz.2 (R.scalar (f q))).symm.trans
            (germAt_res inf_le_right hz (a q)).symm)))
  have hcov : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv _⟩
  obtain ⟨s,hs,_⟩ := R.space.sheaf.existsUnique_gluing' V U i hcov a hc
  refine ⟨s,fun p ↦ ?_⟩
  rw [← germAt_res (i p).le (hv p) s]
  exact (congrArg (germAt R (hv p)) (hs p)).trans (germAt_res le_top (hv p) (R.scalar _))

theorem scalar_value {s : Sections R.space U} {f : U → ℂ}
    (hs : ScalarGerms R s f) (x : U) : R.value x s = f x := by
  have he := (hs x).trans (germAt_res le_top x.property (R.scalar (f x))).symm
  exact (congrArg (R.germValue x.val) he).trans (eval_constant x (f x))

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
