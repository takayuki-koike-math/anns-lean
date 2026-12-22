module

public import ANNSUedaBridge.FormalModuleAction
public import ANNSUedaBridge.FormalModuleReflection

/-! # ANNS IV.2.19. Exactness at the first and middle terms over every open subset of the center -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

variable {S : ShortComplex (Sh R)}

theorem value_injective (h : IsComplexSpace R) (J : DefiningIdeal R)
    (f : M ⟶ N) [Mono f] (hn : Coherent N) (x : R.space) :
    Injective (onValue J f x) := by
  let : IsNoetherianRing (LocalRing R x) := h.noetherian x
  let := finite_stalk hn.1 x
  exact AdicCompletion.map_injective _ (at_injective f x)

theorem vectors_injective (h : IsComplexSpace R) (J : DefiningIdeal R)
    (f : M ⟶ N) [Mono f] (hn : Coherent N) (U : Opens C) :
    Injective (onVectors J f U) := by
  intro s t e
  exact sections_ext fun p => value_injective h J f hn _ (congrArg (fun z => z.val p) e)

theorem value_exact (h : IsComplexSpace R) (J : DefiningIdeal R)
    (e : S.ShortExact) (hn : Coherent S.X₂) (x : R.space) :
    Function.Exact (onValue J S.f x) (onValue J S.g x) := by
  let : IsNoetherianRing (LocalRing R x) := h.noetherian x
  let := finite_stalk hn.1 x
  have := e.mono_f
  have := e.epi_g
  exact AdicCompletion.map_exact (I := J.atPoint x) (at_injective S.f x) (exactAt e.exact x) (at_surjective S.g x)

/-- No shrinking of the open is needed for the unique inverse image at
the middle term. The pointwise inverse is regular by the local bound. -/
theorem vectors_exact (h : IsComplexSpace R) (hj : J.IsCoherent) (e : S.ShortExact)
    (hm : Coherent S.X₁) (hn : Coherent S.X₂) (U : Opens C) :
    Function.Exact (onVectors J S.f U) (onVectors J S.g U) := by
  have := e.mono_f
  intro t
  constructor
  · intro ht
    have aux (p : U) : ∃ z : Value J S.X₁ p.val, onValue J S.f p.val.val z = t.val p :=
      (value_exact h J e hn _ _).mp (congrArg (fun z => z.val p) ht)
    choose z hz using aux
    have u : Regular J S.X₂ (U:=U) (fun p => onValue J S.f p.val.val (z p)) :=
      (show t.val = _ from (funext hz).symm) ▸ (show Regular J S.X₂ t.val from t.property)
    exact ⟨⟨z,reflect_regular h hj hm hn S.f (z := z) u⟩,sections_ext hz⟩
  · rintro ⟨s,rfl⟩
    rw [← onVectors_comp,S.zero,onVectors_zero]

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
