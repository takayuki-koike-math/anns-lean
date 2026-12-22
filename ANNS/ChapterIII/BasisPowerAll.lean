module

public import ANNS.ChapterIII.BasisPowerSucc

/-! # Powers indexed by arbitrary finite sets of labels. -/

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
open Resolution.StrictBlowup ANNS.ChapterIII.ComplexGeometry.Atlas

variable {n : ℕ}

theorem Power.exists_fin (h : IsComplexSpace R) (hr : Reduced R) (n : ℕ) :
    Nonempty (Power (Fin n) R) := by
  induction n with
  | zero => exact ⟨Power.zero R⟩
  | succ n ih =>
    obtain ⟨P⟩ := ih
    obtain ⟨D⟩ := Resolution.StrictBlowup.Product.exists_data h hr P.complex P.reduced
    exact ⟨P.succ D⟩

def Power.reindex (P : Power J R) (e : J ≃ I) : Power I R where
  obj := P.obj
  complex := P.complex
  reduced := P.reduced
  coord i := P.coord (e.symm i)
  chart := P.chart.trans (Homeomorph.piCongrLeft («Y» := fun _ => R.space) e)
  value x i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Homeomorph.trans_apply,Homeomorph.piCongrLeft_apply_apply,e.symm_apply_apply]
    exact P.value _ _
  universal := by
    intro S h f
    obtain ⟨g,hg,hu⟩ := P.universal h (f ∘ e)
    refine ⟨g,fun i => ?_,fun z hz => hu z fun j => ?_⟩
    · simpa only [Function.comp_apply,e.apply_symm_apply] using hg (e.symm i)
    · simpa only [Function.comp_apply,e.symm_apply_apply] using hz (e j)

theorem Power.exists_all (I : Type) [Finite I] (h : IsComplexSpace R) (hr : Reduced R) :
    Nonempty (Power I R) := by
  let _ := Fintype.ofFinite I
  obtain ⟨P⟩ := Power.exists_fin h hr (Fintype.card I)
  exact ⟨P.reindex (Fintype.equivFin I).symm⟩

end Configuration
end ANNS.ChapterIII.SteinCover.Basis
