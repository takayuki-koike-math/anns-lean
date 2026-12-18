module

public import Oka.AnalyticSpacePasteTests
public import Oka.AnalyticSpaceOpenIso
public import Oka.AnalyticSpaceBaseFlatProducts

/-! Invariance of the infinitesimal tests under a pullback square over the identity morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y : AnalyticSpace}

def pullIdentity (Y : AnalyticSpace) : pull (𝟙 Y) ≅ 𝟭 (SheafOfModules.{0} Y.R) :=
  (Ringed.adjunction (identity Y).lift.σ).leftAdjointUniq CategoryTheory.Adjunction.id

theorem pull_id_mono {P Q : SheafOfModules.{0} Y.R} (v : P ⟶ Q) :
    Mono ((pull (𝟙 Y)).map v) ↔ Mono v := by
  rw [← mono_comp_iff_of_mono _ ((pullIdentity Y).hom.app Q),
    (pullIdentity Y).hom.naturality,mono_comp_iff_of_isIso]
  rfl

theorem pull_id_epi {P Q : SheafOfModules.{0} Y.R} (v : P ⟶ Q) :
    Epi ((pull (𝟙 Y)).map v) ↔ Epi v := by
  rw [← epi_comp_iff_of_isIso _ ((pullIdentity Y).hom.app Q),
    (pullIdentity Y).hom.naturality,epi_comp_iff_of_epi]
  rfl

theorem pull_id_iso {P Q : SheafOfModules.{0} Y.R} (v : P ⟶ Q) :
    IsIso ((pull (𝟙 Y)).map v) ↔ IsIso v := by
  rw [← isIso_comp_right_iff _ ((pullIdentity Y).hom.app Q),
    (pullIdentity Y).hom.naturality,isIso_comp_left_iff]
  rfl

variable {j : W ⟶ X} {g : W ⟶ Y} {f : X ⟶ Y} (s : IsPullback j g f (𝟙 Y))
variable {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M) (m : Coherent X.R M)
variable {P : SheafOfModules.{0} Y.R} {q : ℕ} (v : P ⟶ (image f q).obj M)
include h m

theorem identity_tests :
    (Mono (changeOf v s) ↔ Mono v) ∧ (Epi (changeOf v s) ↔ Epi v) ∧
      (IsIso (changeOf v s) ↔ IsIso v) := by
  have := flat_change s h m (open_flat (OpenImmersion.identity Y)) q
  unfold changeOf
  rw [mono_comp_iff_of_mono,epi_comp_iff_of_isIso,isIso_comp_right_iff,
    pull_id_mono,pull_id_epi,pull_id_iso]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
