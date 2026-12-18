module

public import Oka.AnalyticSpaceProjectionCoefficients
public import Oka.AnalyticSpacePasteIdentity

/-! The projection morphism for the structure sheaf is invertible without any hypothesis on the map or the sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange ProperImage


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

theorem unit_id (N : SheafOfModules.{0} Y.R) :
    IsIso (Ringed.unit (AnalyticSpace.identity Y).lift.σ N) := by
  let d := direct (AnalyticSpace.identity Y).lift.σ
  have e : Ringed.unit (AnalyticSpace.identity Y).lift.σ N ≫ d.map ((pullIdentity Y).hom.app N) = 𝟙 N :=
    CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app
      (Ringed.adjunction (identity Y).lift.σ) CategoryTheory.Adjunction.id N
  rw [← isIso_comp_right_iff _ (d.map ((pullIdentity Y).hom.app N)),e]
  infer_instance

theorem finite_id (Y : AnalyticSpace) : FiniteOver (AnalyticSpace.identity Y).base :=
  UnitMap.finite_of_injective _ isProperMap_id Function.injective_id

theorem identity_change (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :
    IsIso (change (IsPullback.of_id_snd (f := f)).flip q M) := by
  let s := (IsPullback.of_id_snd (f := f)).flip
  let u := Ringed.unit (AnalyticSpace.identity X).lift.σ M
  let _ := unit_id M
  let _ := exchange_iso s.w u (finite_id X) (finite_id Y) q
  let _ := unit_id ((image f q).obj M)
  apply (FibreStalk.push_iso (AnalyticSpace.identity Y).lift.σ Y.scalars Y.scalars
    (RingHom.ext (AnalyticSpace.identity Y).constants) (finite_id Y) _).mp
  rw [← isIso_comp_left_iff (Ringed.unit (AnalyticSpace.identity Y).lift.σ ((image f q).obj M))]
  change IsIso (Ringed.unit (AnalyticSpace.identity Y).lift.σ ((image f q).obj M) ≫
    (direct (AnalyticSpace.identity Y).lift.σ).map (Ringed.adjoint (AnalyticSpace.identity Y).lift.σ (exchange s.w u q)))
  rw [Ringed.triangle]
  infer_instance

theorem unit (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :
    IsIso (arrow f (SheafOfModules.unit Y.R) M q) :=
  (change_iso (IsPullback.of_id_snd (f := f)).flip M q isProperMap_id
    (finite_id Y)).mpr (identity_change q f M)
end Projection
end Oka.Grauert.AnalyticSpace
