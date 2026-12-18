module

public import Oka.FunctionStalk
public import Oka.ManifoldThird
public import Oka.Normalization

/-! The actual stalk of the weak sheaf, compared with the integral closure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf
variable (E) (D : Opens X) (S : Set X)

theorem underlying_additive :
    (ringSheaf E (D : Set X) S).obj ⋙ forget₂ RingCat AddCommGrpCat =
      (weakSheaf E D S).val.presheaf := rfl

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (D : Opens V) (Z : Set V) (p : D)
local notation "R" => ringSheaf V (D : Set V) (smooth Z)

theorem weak_stalk :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of D) (R).obj p ≃+* WeakLocal Z p.val) := by
  apply StalkModel.functions (D : Set V) (smooth Z) p (R).obj
    (Filter.Eventually.mono (show ∀ᶠ z in 𝓝 p.val, z ∈ D from D.isOpen.mem_nhds p.property)
      (fun _ hz _ => hz))
    (weakSubring Z p.val).subtype Subtype.val_injective
    (ringValue V (D : Set V) (smooth Z))
  · intros; rfl
  · intro U s t he
    change (show WeakSection V (D : Set V) (smooth Z) U from s) = (show WeakSection V (D : Set V) (smooth Z) U from t)
    exact Subtype.ext (funext fun x => funext fun h => he x h.down)
  · intro U hp s
    obtain ⟨f,hf,hg⟩ := exists_function V D (smooth Z) U s
    refine ⟨weakClass (weakNear_flat.mp (hg ⟨p,hp⟩)),f,rfl,Eventually.of_forall ?_⟩
    rintro _ x hx rfl
    exact (hf x ⟨hx⟩).symm
  · intro a
    obtain ⟨f,hf,rfl⟩ := weak_surj a
    obtain ⟨L,hsub,ho,hp⟩ := mem_nhds_iff.mp hf.near
    let U : Opens D := ⟨Subtype.val ⁻¹' L,ho.preimage continuous_subtypeVal⟩
    exact ⟨U,hp,ofFunction V D (smooth Z) U f (fun x => weakNear_flat.mpr
      (hsub x.property)),f,rfl,fun _ _ => rfl⟩

theorem weak_stalk_normalization (hZ : Second.AnalyticSetAt Z p.val) :
    Nonempty (TopCat.Presheaf.stalk (C := RingCat.{0}) (X := TopCat.of D) (R).obj p ≃+* Normalization Z p.val) := by
  obtain ⟨e⟩ := weak_stalk D Z p
  exact ⟨e.trans (normalizationEquiv hZ).toRingEquiv⟩

end

end Oka.Third
