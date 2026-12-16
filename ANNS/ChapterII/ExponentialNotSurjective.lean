module

public import ANNS.ChapterII.HolomorphicExponential

/-! # ANNS II.3.60 and Exercise II.2(ii). Failure of right exactness on global sections -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory TopologicalSpace Opposite

namespace ANNS.ChapterII

namespace AnnularExponential

theorem continuous_scalar {U : Opens base} (s : additive.group U) : Continuous s.val := by
  apply (TopCat.continuousLocal base ℂ).locality
  intro x
  obtain ⟨V,hx,i,g,hg⟩ := s.property x
  refine ⟨V,hx,i,?_⟩
  have hc : Continuous (fun y : V ↦ g (point y)) := by
    have hp : Continuous (point (U := V)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact continuous_iff_continuousAt.mpr fun y ↦ (hg y).1.continuousAt.comp hp.continuousAt
  exact (show (fun y : V ↦ g (point y)) = _ from funext fun y ↦ (hg y).2) ▸ hc

def coordinateFun (x : (⊤ : Opens base)) : UnitsAdd :=
  Additive.ofMul (Units.mk0 (point x) (nonzero x.val))

def coordinate : units.group ⊤ := by
  have h : unitRep.pred coordinateFun :=
    ⟨id,fun _ ↦ ⟨differentiableAt_id,rfl⟩⟩
  exact ⟨coordinateFun,TopCat.PrelocalPredicate.sheafifyOf h⟩

theorem no_preimage (s : additive.group ⊤) :
    exponential.hom.app (op ⊤) s ≠ coordinate := by
  intro h
  let j : domain → (⊤ : Opens base) := fun x ↦ ⟨x,trivial⟩
  have hc : Continuous j := continuous_id.subtype_mk _
  apply no_continuous_log (fun x ↦ s.val (j x) * period)
    (((continuous_scalar s).comp hc).mul continuous_const)
  exact fun x ↦ congrArg (fun t : units.group ⊤ ↦ unitValue (t.val (j x))) h

theorem not_surjective :
    ¬ Function.Surjective (exponential.hom.app (op ⊤)) := by
  intro h
  obtain ⟨s,hs⟩ := h coordinate
  exact no_preimage s hs

theorem remark_3_60_counterexample :
    Epi exponential ∧ ¬ Function.Surjective (exponential.hom.app (op ⊤)) :=
  ⟨exponential_epi,not_surjective⟩

end AnnularExponential

end ANNS.ChapterII
