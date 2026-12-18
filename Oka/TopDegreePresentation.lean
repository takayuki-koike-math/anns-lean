module

public import Oka.TopDegreeTensor
public import Oka.AnalyticSpaceProjectionRetract

/-! The projection formula in top degree for coefficients with a presentation by finite summands of free modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open BaseChange Projection
attribute [local instance] Projection.additive Projection.pull_additive Projection.image_additive

theorem target_exact (t : Upper f M q) (m : Coherent X.R M)
    (C : ShortComplex (SheafOfModules.{0} Y.R)) (h : C.Exact) [Epi C.g]
    (a : Coherent Y.R C.X₁) (b : Coherent Y.R C.X₂) (c : Coherent Y.R C.X₃) :
    (C.map (pull f ⋙ Tensor.right M ⋙ image f q)).Exact ∧
      Epi (C.map (pull f ⋙ Tensor.right M ⋙ image f q)).g := by
  let D := C.map (pull f)
  obtain ⟨l,e⟩ := pull_exact f C h
  let F := D.map (Tensor.right M)
  have r : F.Exact := tensor_exact M D l
  have s : Epi F.g := tensor_epi M D
  have ca : Coherent X.R F.X₁ := Tensor.coherent (coherent_pull f a) m
  have cb : Coherent X.R F.X₂ := Tensor.coherent (coherent_pull f b) m
  have cc : Coherent X.R F.X₃ := Tensor.coherent (coherent_pull f c) m
  have ia : moduleSupport F.X₁ ⊆ moduleSupport M :=
    (Tensor.support (coherent_pull f a) m).le.trans inter_subset_right
  have ib : moduleSupport F.X₂ ⊆ moduleSupport M :=
    (Tensor.support (coherent_pull f b) m).le.trans inter_subset_right
  exact ⟨right_exact t F r ia ca cb cc,epi t F.g ib cb cc⟩

theorem presented (t : Upper f M q) (m : Coherent X.R M)
    (C : ShortComplex (SheafOfModules.{0} Y.R)) (h : C.Exact) [Epi C.g]
    (a : Coherent Y.R C.X₁) (b : Coherent Y.R C.X₂) (c : Coherent Y.R C.X₃)
    (p : FiniteSummand (Y := Y) C.X₁) (r : FiniteSummand (Y := Y) C.X₂) :
    IsIso (arrow f C.X₃ M q) := by
  let η := transformation f M q
  obtain ⟨l,e⟩ := target_exact t m C h a b c
  have u := tensor_epi ((image f q).obj M) C
  have : IsIso (η.app C.X₁) := summand q p
  have : IsIso (η.app C.X₂) := summand q r
  exact last_iso (C.map (Tensor.right ((image f q).obj M))) _ l
    (η.app C.X₁) (η.app C.X₂) (η.app C.X₃)
    (η.naturality C.f).symm (η.naturality C.g).symm
end Oka.Grauert.AnalyticSpace.TopDegree
