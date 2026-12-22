module

public import ANNS.ChapterIII.KazamaTwoPatches

/-! # ANNS III.2.199. Compact convergence on sections over any open subset of the suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 856000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}

theorem pointValue_cont (f : O A hu W) : Continuous (pointValue A hu f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (Atlas.extend_good (asRing A hu f) x.property).continuousAt
  exact (h.comp (continuous_subtypeVal.continuousAt (x:=x))).congr
    (Eventually.of_forall fun y => Atlas.extend_eq (asRing A hu f) y)

def asFunction (W : Opens (Total A hu)) : O A hu W →ₗ[ℂ] C(W,ℂ) where
  toFun f := ⟨pointValue A hu f,pointValue_cont A hu f⟩
  map_add' f g := ContinuousMap.ext (pointValue_add A hu f g)
  map_smul' z f := ContinuousMap.ext (pointValue_smul A hu z f)

abbrev sectionTop (W : Opens (Total A hu)) : TopologicalSpace (O A hu W) :=
  TopologicalSpace.induced (asFunction A hu W) inferInstance

theorem asFunction_embedding (W : Opens (Total A hu)) :
    let _ := sectionTop A hu W
    IsEmbedding (asFunction A hu W) := by
  let _ := sectionTop A hu W
  exact ⟨⟨rfl⟩,fun _ _ e => extO A hu (fun x => congrArg (fun f : C(W,ℂ) => f x) e)⟩

def onPatch (p : 0 < r) (m : MapsTo (π A hu) (patch U r R) W) : C(↥(patch U r R),W) :=
  ⟨fun x => ⟨π A hu x.val,m x.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      ((π_cont A hu).mono (show patch U r R ⊆ upstairs from
        fun _ hx => from_annulus p hx.1))).subtype_mk _⟩

theorem onPatch_open (p : 0 < r) (m : MapsTo (π A hu) (patch U r R) W) :
    IsOpenMap (onPatch A hu p m) := by
  intro S o
  have e : onPatch A hu p m '' S =
      Subtype.val ⁻¹' ((patch U r R).domRestrict (π A hu) '' S) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,k⟩
    exact ⟨x,hx,Subtype.ext k⟩
  rw [e]
  exact (π_map_open A hu (patch_open U r R)
    (fun _ hx => from_annulus p hx.1) S o).preimage continuous_subtypeVal

theorem viaPatch (p : 0 < r) (m : MapsTo (π A hu) (patch U r R) W) (f : O A hu W) :
    readBand (readPatch A hu W p m f) = (asFunction A hu W f).comp (onPatch A hu p m) :=
  ContinuousMap.ext (readPatch_apply A hu p m f)

theorem readPatch_cont (p : 0 < r) (m : MapsTo (π A hu) (patch U r R) W) :
    let _ := sectionTop A hu W
    Continuous (readPatch A hu W p m) := by
  let _ := sectionTop A hu W
  apply continuous_band
  exact ((ContinuousMap.continuous_precomp (Z:=ℂ) (onPatch A hu p m)).comp
    (asFunction_embedding A hu W).continuous).congr fun f => (viaPatch A hu p m f).symm

end ANNS.ChapterIII.Kazama.Suspension

