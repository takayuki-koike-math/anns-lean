module

public import ANNS.ChapterIII.BasisPowerAction

/-! # Analytic realization of the relabeling quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
variable {V : Opens (I → R.space)} {G : Subgroup (Equiv.Perm I)}

structure Space (R : LocRingSpC) (V : Opens (I → R.space)) (G : Subgroup (Equiv.Perm I)) where
  power : Power I R
  model : QuotientModel.Model (power.domain V) (forget G ∘ power.view V)

theorem exists_space [Finite I] (r : IsComplexSpace R) (hr : Reduced R)
    (a : Stable G V) (hf : Free G V) : Nonempty (Space R V G) := by
  let := r.hausdorff
  let := a.relabel.hausdorff (topology G V)
  obtain ⟨P⟩ := Power.exists_all I r hr
  have e := (a.local_homeo hf).comp (P.view V).isLocalHomeomorph
  have u := (topology G V).surjective.comp (P.view V).surjective
  obtain ⟨M⟩ := QuotientModel.exists_model (P.domain_complex V)
    (P.domain_reduced V) e u (P.motion V a)
  exact ⟨P,M⟩

namespace Space
variable (D : Space R V G)
abbrev obj := D.model.obj
def point : V → D.obj.space := D.model.proj.val.base ∘ (D.power.view V).symm

theorem continuous : Continuous D.point :=
  D.model.proj.val.base.hom.continuous.comp (D.power.view V).symm.continuous

theorem identify (x : V) : D.model.identify (D.point x) = forget G x := by
  refine (D.model.agrees ((D.power.view V).symm x)).trans ?_
  exact congrArg (forget G) ((D.power.view V).apply_symm_apply x)

theorem surjective : Surjective D.point := by
  intro y
  obtain ⟨x,hx⟩ := (topology G V).surjective (D.model.identify y)
  exact ⟨x,D.model.identify.injective ((D.identify x).trans hx)⟩

theorem relabel (a : Stable G V) : Relabel G V D.point where
  stable := a
  orbit x y := by
    rw [← D.model.identify.injective.eq_iff,D.identify,D.identify]
    exact a.relabel.orbit x y

end Space
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
