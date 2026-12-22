module

public import ANNSUedaBridge.RossiSurface
public import ANNSUedaBridge.NonseparatedLine

/-! # ANNS IV.6.15. Separation, finite images, and arbitrary finite frames -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
open scoped Center.Layer Line.GlobalJet

variable [T2Space X] [SecondCountableTopology X]

open ANNS.ChapterV.Surface

variable (hr : ReducedAnalyticCurve C) (s : Strong X) (z : C = center X)
include hr s z

theorem finite_image (D : Panels C) : FiniteDimensional ℂ (LinearMap.range D.toGerm) := by
  obtain ⟨n,k⟩ := panel_test hr s z D
  let _ := Center.reduced_finiteHOne hr (compact_center (L:=modelAtlas X) s z) n
  apply FiniteDimensional.of_injective
    (f := (linearRestriction C n).comp (LinearMap.range D.toGerm).subtype)
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨_,u,rfl⟩ h
  exact Subtype.ext ((k u).mp h)

theorem separated {ι : Type} (P : ι → Panels C) :
    @T2Space (convergent C).HOne (Families.topology P) :=
  Families.separated_of_formal P hr (compact_center (L:=modelAtlas X) s z) (surface_6_15 hr s z)

/-- Trivializations on the different thickenings need not be chosen compatibly. -/
theorem analytic_iff_all_jets {T : Type} {B : T → Set X} (P : Line B) (h : C ⊆ ⋃ i,B i) :
    P.TrivialNear C ↔ ∀ n,P.JetTrivial C n := by
  rw [Center.proposition_6_7 hr (compact_center (L:=modelAtlas X) s z) P h]
  exact ⟨P.formal_of_trivial h,surface_6_15 hr s z P h⟩

theorem rho_injective : Injective (AnalyticPicard.rho C) :=
  (AnalyticPicard.fplb_iff).mp (surface_6_15 hr s z)

end RossiTest
end
end ANNS.ChapterIV.JetTopology
