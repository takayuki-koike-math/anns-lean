module

public import ANNS.ChapterIII.GrauertPotential

/-! # ANNS III.2.190. Compactness of all closed sublevels on the band -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Plurisubharmonic Plurisubharmonic.Chain Jet
variable {z : H 2}

def rho (a b : ℝ) : band a b → ℝ := potential a b ∘ Subtype.val

theorem sublevel_image (p : a < b) (j : b ≤ a+1) (s : ℝ) :
    (Subtype.val : band a b → T) '' {y | rho a b y ≤ s} =
      {x : T | x 0 ∈ ((↑) : ℝ → Circle) '' closedPart a b s} := by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    have h := at_height j y.property
    exact ⟨height a y,⟨⟨h.1.le,h.2.le⟩,(sublevel h).mp hy⟩,coe_height a y⟩
  rintro x ⟨u,hu,r⟩
  have i := part_inside p hu
  have e : x ∈ level u := r.symm
  refine ⟨⟨x,level_in_band i e⟩,?_,rfl⟩
  change barrier a b (height a x) ≤ s
  rw [at_level j i e]
  exact (sublevel i).mpr hu.2

theorem compact_sublevels (p : a < b) (j : b ≤ a+1) (s : ℝ) :
    IsCompact {y | rho a b y ≤ s} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,sublevel_image p j s]
  have c : Continuous ((↑) : ℝ → Circle) :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).continuous
  exact (((compact_part a b s).image c).isClosed.preimage (continuous_apply 0)).isCompact

theorem compact_closure (p : a < b) (j : b ≤ a+1) (s : ℝ) :
    IsCompact (closure {y | rho a b y < s}) := by
  have k := compact_sublevels p j s
  exact k.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y h => (show rho a b y < s from h).le) k.isClosed)

theorem real_pull {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Atlas Y} {B : Atlas Z} {f : Y → Z} {g : Z → ℝ} {y : Y}
    {l : WithTop ℕ∞} (k : B.RealCAt l g (f y)) (h : A.RegularAt B f y) :
    A.RealCAt l (g ∘ f) y := by
  let a := A.chart y
  let b := B.chart (f y)
  have s : ContDiffAt ℝ l (g ∘ b.e.symm) (Chart.coord a b f (a.e y)) := by
    rw [Chart.coord_at (A.mem y)]
    exact k
  apply (s.comp (a.e y) (h.2.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(a.e.tendsto_symm (A.mem y)).eventually
    (h.1.eventually (b.e.eventually_left_inverse (B.mem _)))] with z hz
  exact congrArg g hz.symm

theorem smooth_rho (θ : ℝ) (j : b ≤ a+1) :
    ((torusAtlas θ).openAtlas (band a b)).RealCOn ∞ (rho a b) univ :=
  fun x _ => real_pull (smooth θ j _ x.property)
    (((torusAtlas θ).open_embedding (band a b)).immersion.regular x)

theorem psh_rho (θ : ℝ) (j : b ≤ a+1) :
    ((torusAtlas θ).openAtlas (band a b)).PshOn (Plane.ofReal (rho a b)) univ :=
  (Atlas.psh_open (torusAtlas θ) (band a b) (Plane.ofReal (potential a b))).mpr (psh θ j)

end ANNS.ChapterIII.GrauertTorus

