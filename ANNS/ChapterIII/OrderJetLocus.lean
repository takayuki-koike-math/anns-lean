module

public import ANNS.ChapterIII.OrderDiagonalJets
public import ANNS.ChapterIII.RationalLelongLevels
public import ANNS.ChapterIII.SectionLelong

/-! # ANNS III.2.104. Analyticity of order loci on open subsets and descent under an open immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}


open Siu

theorem model_equation {g : H n → ℂ} (hg : AnalyticOnNhd ℂ g D) :
    AnalyticSubset (model D) {z : D | g z = 0} := by
  let s := (Atlas.domain D).ofGood ⊤ (fun z ↦ g z.val)
    (fun y _ ↦ (domain_iff (u := g) (fun _ ↦ rfl)).mpr (hg _ y.property))
  intro z
  refine ⟨⊤,trivial,1,fun _ ↦ s,fun y ↦ ?_⟩
  refine ⟨fun hy _ ↦ (Atlas.value (A := Atlas.domain D) s y).trans hy,
    fun hy ↦ (Atlas.value (A := Atlas.domain D) s y).symm.trans (hy 0)⟩

theorem chart_order_analytic {g : H n → ℂ} (hg : AnalyticOnNhd ℂ g D) (k : ℕ) :
    AnalyticSubset (model D) {z : D | (k:ℕ∞) ≤ pointOrder (Oka.germAt g z (hg _ z.property))} := by
  let F (i : Fin k × H n) := {z : D | diagonalJet i.1 i.2 g z = 0}
  have he : {z : D | (k:ℕ∞) ≤ pointOrder (Oka.germAt g z (hg _ z.property))} = ⋂ i,F i := by
    ext z
    rw [mem_ofPred_eq,jet_order,mem_iInter]
    exact ⟨fun h i ↦ h i.1 i.1.isLt i.2,fun h j hj v ↦ h (⟨j,hj⟩,v)⟩
  rw [he]
  exact analytic_iInter (example_2_31_i (example_2_3_domain D)) F
    (fun i ↦ model_equation (jet_analytic hg i.1 i.2))

theorem analytic_at_image {B₀ : Set R.space} {Q : LocRingSpC} (i : Q ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (z : Q.space) {D₀ : Set Q.space}
    (ha : Branches.Analytic Q z (setGerm Q z D₀)) (he : ∀ y : Q.space,i.val.base y ∈ B₀ ↔ y ∈ D₀) :
    Branches.Analytic R (i.val.base z) (setGerm R (i.val.base z) B₀) := by
  obtain ⟨U,hu,m,s,hs⟩ := Branches.equations_iff.mp ha
  have hx : i.val.base z ∈ imageOpen i U := ⟨z,hu,rfl⟩
  apply Branches.equations_iff.mpr
  refine ⟨imageOpen i U,hx,m,fun j ↦ LocRingSpC.extend i U (s j),fun y ↦ ?_⟩
  obtain ⟨_,⟨w,hw,rfl⟩⟩ := y
  refine ((he w).trans (hs ⟨w,hw⟩)).trans (forall_congr' fun j ↦ ?_)
  exact iff_of_eq (congrArg (· = 0) (LocRingSpC.value_extend i U (s j) ⟨w,hw⟩).symm)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
