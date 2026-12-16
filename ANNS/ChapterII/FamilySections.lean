module

public import ANNS.ChapterII.LocalDRSupport
public import ANNS.ChapterII.SupportChangeFunctor

/-! # ANNS II.3.70–74. Smooth resolutions with a prescribed family of supports. -/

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

abbrev Hs {X : TopCat.{0}} (S : Supports X) (q : ℕ) :=
  cohomologyWithSupports (Coeff X) S q ⋙ toComplex X

/-- The differentials need only be linear for the locally constant scalars. -/
theorem smooth_supported (hs : S.Enlarges) {D : Diagram E X}
    {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a) :
    IsAcyclicResolution (gamma (Coeff X) S) D.K a := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  refine ⟨(mono_iff_injective_stalkMap a).mpr h.mono,local_resolution_first _ h,
    local_resolution_exact _ h,?_⟩
  intro n
  obtain ⟨M,⟨e⟩⟩ := h.terms n
  exact proposition_3_70_ii _ _ hs
    (soft_of_iso _ e (soft_restrict _ _ M (example_3_64_smooth 𝓘(ℝ,E) X M).2.1))

namespace Weights
variable (w : Weights E P) (v : Weights E Q) (f : LinearOpenPresheaf.Hom P Q)

def withSupport : Submodule ℂ (P.obj ⊤) where
  carrier := {s | w.support s ∈ S.sets}
  zero_mem' := (supported (Coeff X) S w.term).zero_mem
  add_mem' := (supported (Coeff X) S w.term).add_mem
  smul_mem' z s h := by
    change w.support (z • s) ∈ S.sets
    rw [← w.scalar_smul]
    exact (supported (Coeff X) S w.term).smul_mem (scalars X z) h

def withSupportEquiv :
    (toComplex X).obj ((gamma (Coeff X) S).obj w.term) ≃ₗ[ℂ] w.withSupport S where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' z s := Subtype.ext (w.scalar_smul z
    (show supported (Coeff X) S w.term from s).val)

def withSupportMap : w.withSupport S →ₗ[ℂ] v.withSupport S where
  toFun s := ⟨f.component ⊤ s.val,S.smaller s.property
    (supp_image (Coeff X) (w.map v f) s.val) (v.support_closed _)⟩
  map_add' x y := Subtype.ext (map_add (f.component ⊤) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (f.component ⊤) z x.val)

end Weights

end ANNS.ChapterII.LocalDeRham
