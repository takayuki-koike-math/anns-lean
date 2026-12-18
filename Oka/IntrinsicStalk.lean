module

public import Oka.WeakSheafStalk
public import Oka.ReducedStalk
public import Oka.IntrinsicThird

/-! Stalks on Z itself. The weak sheaf corresponds to normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

open AnalyticSheaf Third SiteSections
variable (Z : Set V) (p : Z)

local notation "R" => Third.ringSheaf V Z (smooth Z)

theorem weak_stalk :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of Z) (R).obj p ≃+* WeakLocal Z p.val) := by
  apply StalkModel.functions Z (smooth Z) p (R).obj
    (Eventually.of_forall fun _ hz => hz.1)
    (weakSubring Z p.val).subtype Subtype.val_injective
    (ringValue V Z (smooth Z))
  · intros; rfl
  · intro U s t he
    change (show WeakSection V Z (smooth Z) U from s) = (show WeakSection V Z (smooth Z) U from t)
    exact Subtype.ext (funext fun x => funext fun h => he x h.down)
  · intro U hp s
    obtain ⟨f,hf,hg⟩ := represent V Z (smooth Z) (fun _ hz => hz.1) U s
    refine ⟨weakClass (weakNear_flat.mp (hg ⟨p,hp⟩)),f,rfl,Eventually.of_forall ?_⟩
    rintro _ x hx rfl
    exact (hf x ⟨hx⟩).symm
  · intro a
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨L,hsub,ho,hp⟩ := mem_nhds_iff.mp hf.near
    let U : Opens Z := ⟨Subtype.val ⁻¹' L,ho.preimage continuous_subtypeVal⟩
    exact ⟨U,hp,makeSection V Z (smooth Z) U f (fun x => weakNear_flat.mpr
      (hsub x.property)),f,rfl,fun _ _ => rfl⟩

theorem weak_stalk_normalization (hZ : Second.AnalyticSetAt Z p.val) :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of Z) (R).obj p ≃+* Normalization Z p.val) := by
  obtain ⟨e⟩ := weak_stalk Z p
  exact ⟨e.trans (normalizationEquiv hZ).toRingEquiv⟩

theorem structure_stalk :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of Z)
      (structureOn V Z).obj p ≃+* LocalRing Z p.val) := by
  apply StalkModel.functions Z Z p (structureOn V Z).obj
    (Eventually.of_forall fun _ hz => hz) (realize _ _) (realize_injective _ _) (ringValue V Z Z)
  · intros; rfl
  · intro U s t he
    exact scalar_ext V Z s t fun x => he x x.val.property
  · intro U hp s
    obtain ⟨g,hg,he⟩ := scalar_lift V Z (U := U) s p hp
    refine ⟨_,g,realize_apply _ (holNear_analytic.mp hg),?_⟩
    filter_upwards [he] with z hz x _ hx using hz x hx
  · intro a
    obtain ⟨f,hf,rfl⟩ := residue_surj a
    obtain ⟨L,ha,ho,hp⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
    let U : Opens Z := ⟨Subtype.val ⁻¹' L,ho.preimage continuous_subtypeVal⟩
    exact ⟨U,hp,scalar V Z U f (fun x => holNear_analytic.mpr (ha x.property)),
      f,realize_apply _ hf,fun _ _ => rfl⟩

end Oka.Intrinsic
