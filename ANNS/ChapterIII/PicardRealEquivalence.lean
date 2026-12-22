module

public import ANNS.ChapterIII.PicardRealInjection
public import ANNS.ChapterIII.PicardDolbeault
public import ANNS.ChapterIII.PicardRealBetti

/-! # ANNS III.2.138. The actual inclusion H¹(X,ℝ) → H¹(X,O) is a real-linear isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation.Dolbeault
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} {A : Atlas Y}
attribute [local instance] complexOnO realOnO towerOnO
attribute [local instance] realBase
variable [CompactSpace Y] [SecondCountableTopology Y] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)


include g hg in
theorem real_bijective : Bijective (realLinear A.object) := by
  let _ : FiniteDimensional ℝ (Class A.object.space.toTopCat ℝ) :=
    finite_dimension (X:=TopCat.of Y) A
  let _ := finite_O g
  let _ : Module.Finite ℝ (Hs (O A.object) 1) := Module.Finite.trans ℂ _
  have hi := atlas_injective A
  have hd : Module.finrank ℝ (Class A.object.space.toTopCat ℝ) =
      Module.finrank ℝ (Hs (O A.object) 1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Hs (O A.object) 1),
      Complex.finrank_real_complex,complex_dimension (b:=b)]
    exact real_dimension g hg
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def realEquiv : Class (TopCat.of Y) ℝ ≃ₗ[ℝ] Hs (O A.object) 1 :=
  LinearEquiv.ofBijective (realLinear A.object) (real_bijective g hg)

theorem realEquiv_apply (z : Class (TopCat.of Y) ℝ) :
    realEquiv g hg z = Sheaf.H.map (reals A.object) 1 z := rfl

theorem independent {m : ℕ} {b' : A.Pure m} (g' : Fundamental.Metric b') (h' : g'.Kahler) :
    realEquiv g hg = realEquiv g' h' := rfl

theorem integral_apply (k : Class (TopCat.of Y) ℤ) :
    realEquiv g hg (onClass _ integral k) = integralPeriods A.object k :=
  real_integral A.object k

theorem period_image (z : Class (TopCat.of Y) ℝ) :
    realEquiv g hg z ∈ periodGroup A.object ↔ onClass _ turn z = 0 := by
  rw [Cech.kernel]
  change (∃ k,integralPeriods A.object k = realEquiv g hg z) ↔ _
  exact exists_congr fun k => by rw [← integral_apply g hg,(realEquiv g hg).injective.eq_iff]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
