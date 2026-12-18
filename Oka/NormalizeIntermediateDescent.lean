module

public import Oka.NormalizeIntermediateUnique
public import Oka.NormalizeDescendsAt

/-! The intermediate algebra is the smallest one exactly where ordinary functions descend. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem direct_surjective :
    Function.Surjective (AtPoint.morph p (pullUnit u)) ↔
      Function.Surjective (algebraMap (baseStalk A p) (directStalk u p)) := by
  rw [local_surjective]
  constructor
  · intro h z
    obtain ⟨U,_,hu,s,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens X) from trivial)
    obtain ⟨D,k,hd,r,he⟩ := h U hu s
    refine ⟨germ A.R hd r,?_⟩
    rw [direct_germ]
    exact (congrArg (germ (directRing j B.R) hd) he).trans
      (StalkRing.restrict (directRing j B.R) k hd s)
  intro h U hu s
  obtain ⟨x,hx⟩ := h (germ (directRing j B.R) hu s)
  obtain ⟨D,_,hd,r,rfl⟩ := StalkRing.repr x hu
  rw [direct_germ] at hx
  obtain ⟨V,hv,i,k,e⟩ := StalkRing.common hx
  exact ⟨V,k,hv,ρ A.R i r,(pull_res u.ringMap i r).symm.trans e⟩

theorem IsModification.intermediate_bot :
    h.intermediate p = ⊥ ↔ DescendsAt u p := by
  rw [descendsAt_iff h.proper.isClosedMap,direct_surjective]
  constructor
  · intro e z
    have a : h.inclusion p z ∈ h.intermediate p := ⟨z,rfl⟩
    rw [e,Algebra.mem_bot] at a
    obtain ⟨x,hx⟩ := a
    exact ⟨x,h.inclusion_injective p ((h.inclusion_scalar x).trans hx)⟩
  intro t
  apply le_bot_iff.mp
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := t z
  exact Algebra.mem_bot.mpr ⟨x,(h.inclusion_scalar x).symm⟩
end Oka.Grauert.Normalize
