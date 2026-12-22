module

public import ANNS.ChapterIII.BasisPowerDomain
public import ANNS.ChapterIII.QuotientModelExistence

/-! # Every permutation is induced by a holomorphic map. -/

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

namespace Power
variable (P : Power I R) (V : Opens (I → R.space))

/-- The analytic action gives the prescribed relabeling on the
underlying tuples. -/
theorem permute (a : Stable G V) (π : Equiv.Perm I) (hp : π ∈ G) :
    ∃ f : P.domain V ⟶ P.domain V, ∀ x,
      (P.view V (f.val.base x)).val = (P.view V x).val ∘ π := by
  obtain ⟨g,hg,_⟩ := P.universal (P.domain_complex V) (P.proj V ∘ π)
  have he (x : (P.domain V).space) :
      P.chart (g.val.base x) = (P.view V x).val ∘ π := by
    funext i
    rw [P.value,comp_apply,P.eval]
    exact congrArg (fun u : P.domain V ⟶ R => u.val.base x) (hg i)
  let j := inclusion P.obj (P.window V)
  have hi : range g.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    change P.chart (g.val.base x) ∈ V
    rw [he]
    exact a π hp _ (P.view V x).property
  exact ⟨OpenLift.factor j g hi,fun x =>
    (congrArg (fun u : P.domain V ⟶ P.obj => P.chart (u.val.base x))
      (OpenLift.factor_comp j g hi)).trans (he x)⟩

theorem motion (a : Stable G V) :
    QuotientModel.Motion (P.domain V) (forget G ∘ P.view V) := by
  intro x y h
  obtain ⟨π,hπ,e⟩ := (a.relabel.orbit (P.view V x) (P.view V y)).mp h
  obtain ⟨f,hf⟩ := P.permute V a π hπ
  exact ⟨f,(P.view V).injective (Subtype.ext ((hf x).trans e)),
    fun z => ((a.relabel.orbit _ _).mpr ⟨π,hπ,(hf z).symm⟩).symm⟩

end Power
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
