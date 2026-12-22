module

public import ANNS.ChapterIII.KazamaCurveHOne

/-! # ANNS III.2.198. The topology of the base from the quotient of compact-open sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule
attribute [local instance] curveScalar
variable (hu : ‖u‖ = 1) {W L : Opens (Total A hu)}

theorem valAt_cont (s : B A P) : Continuous (valAt A s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (Atlas.extend_good (readRing A s) x.property).continuousAt
  exact (h.comp (continuous_subtypeVal.continuousAt (x:=x))).congr
    (Eventually.of_forall fun y => Atlas.extend_eq (readRing A s) y)

def functionB (P : Opens (Curve A)) : B A P →ₗ[ℂ] C(P,ℂ) where
  toFun s := ⟨valAt A s,valAt_cont A s⟩
  map_add' s t := ContinuousMap.ext (valAt_add A s t)
  map_smul' z s := ContinuousMap.ext (valAt_smul A z s)

abbrev compactB (P : Opens (Curve A)) : TopologicalSpace (B A P) :=
  TopologicalSpace.induced (functionB A P) inferInstance

theorem embeddingB (P : Opens (Curve A)) :
    let _ := compactB A P
    IsEmbedding (functionB A P) := by
  let _ := compactB A P
  exact ⟨⟨rfl⟩,fun _ _ e => extB A (fun x => congrArg (fun f : C(P,ℂ) => f x) e)⟩

theorem seamB_cont :
    let _ := compactB A (bothOpen A)
    Continuous (seamB A) := by
  let _ := compactB A (bothOpen A)
  let _ := (induced_tvs (functionB A (bothOpen A)) (embeddingB A _)).2
  exact (continuous_id.smul (continuous_const (y:=seamUnit A))).congr
    fun z => (seamB_apply A z).symm

def precompose (h : MapsTo (projection A hu) W P) : C(W,P) :=
  ⟨fun x => ⟨projection A hu x.val,h x.property⟩,
    ((projection_cont A hu).comp continuous_subtypeVal).subtype_mk _⟩

theorem pull_cont (h : MapsTo (projection A hu) W P) :
    let _ := compactB A P
    let _ := sectionTop A hu W
    Continuous (pullLinear A hu h) := by
  let _ := compactB A P
  let _ := sectionTop A hu W
  apply continuous_induced_rng.mpr
  exact ((ContinuousMap.continuous_precomp (Z:=ℂ) (precompose A hu h)).comp
    (embeddingB A P).continuous).congr fun s => ContinuousMap.ext (fun x =>
      (pull_val A hu h s x).symm)

theorem connect_cont :
    let _ := compactB A (bothOpen A)
    let _ := curveTopology A
    Continuous (connect A) := by
  let _ := compactB A (bothOpen A)
  let _ := curveTopology A
  let _ := sectionTop A unit_norm (intersection A unit_norm starPlane)
  let _ := oneTopology A unit_norm circular_star
  apply (basisTop A).symm.toHomeomorph.isEmbedding.continuous_iff.mpr
  refine ((reduce (circular_star unit_norm)).continuous.comp
    ((sheafOne A unit_norm circular_star).continuous.comp
      ((connecting_quotient A unit_norm circular_star).continuous.comp
        (pull_cont A unit_norm (projection_both A unit_norm starPlane))))).congr ?_
  intro s
  have e := read_basis A unit_norm (connect A s)
  rw [onClasses_connect] at e
  exact e.symm

theorem curve_quotient :
    let _ := compactB A (bothOpen A)
    let _ := curveTopology A
    IsQuotientMap (connect A) := by
  let _ := compactB A (bothOpen A)
  let _ := curveTopology A
  have j := (seamB_cont A).comp (basisTop A).symm.continuous
  have e : connect A ∘ (seamB A ∘ (basisTop A).symm) = id :=
    funext fun x => (curveBasis A).apply_symm_apply x
  rw [isQuotientMap_iff,isCoinducing_iff]
  refine ⟨fun S => ?_,connect_onto A⟩
  have g : IsOpen (connect A ⁻¹' S) → IsOpen S := by
    intro h
    have b := h.preimage j
    rw [← preimage_comp,e,preimage_id] at b
    exact b
  exact ⟨g,fun h => h.preimage (connect_cont A)⟩

theorem curve_topology_eq :
    curveTopology A = @TopologicalSpace.coinduced _ _ (connect A) (compactB A (bothOpen A)) := by
  let _ := compactB A (bothOpen A)
  let _ := curveTopology A
  exact (curve_quotient A).isCoinducing.eq_coinduced

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
