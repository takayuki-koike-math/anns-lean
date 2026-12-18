module

public import Oka.CuspMap
public import Oka.GrauertEmbedded

/-! The parametrization of the cusp as a map of intrinsic reduced analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap


namespace Cuspidal

abbrev target : Functions Cusp.curve := Stein.subspace Cusp.curve
abbrev source : Functions Cusp.line := Stein.subspace Cusp.line

def origin : Cusp.curve := ⟨0,by simpa only [Cusp.param_zero] using Cusp.param_mem 0⟩

theorem analytic : ∀ p ∈ Cusp.curve, AnalyticSetAt Cusp.curve p := fun p _ => Cusp.analytic p

abbrev parametrization : TopCat.of Cusp.line ⟶ TopCat.of Cusp.curve := Cusp.finite.map

theorem onSets : OnSets Cusp.homeo := fun t =>
  ⟨Cusp.param,Cusp.param_analytic t.val,Eventually.of_forall fun _ => rfl⟩

def morphism : Grauert.Map source target parametrization :=
  setMap Cusp.finite.space analytic onSets Cusp.homeo.continuous

theorem finite : FiniteOver parametrization := Cusp.finite.finiteOver

theorem proper : IsProperMap parametrization := Cusp.homeo.isProperMap

theorem bijective : Function.Bijective parametrization := Cusp.homeo.bijective

theorem ratio_point (x : Cusp.curve) :
    parametrization (Cusp.homeo.symm x) = x := Cusp.homeo.apply_symm_apply x

theorem part_iff (x : Cusp.curve) : x.val ∈ Cusp.part ↔ x ≠ origin := by
  refine ⟨fun k e => k.2 (congrArg (fun z : Cusp.curve => z.val.1) e),fun e => ⟨x.property,?_⟩⟩
  intro h
  have b := Cusp.right x.property
  rw [show Cusp.ratio x.val = 0 by simp [Cusp.ratio,h],Cusp.param_zero] at b
  exact e (Subtype.ext b.symm)

end Cuspidal
end Oka.Grauert.Normalize
