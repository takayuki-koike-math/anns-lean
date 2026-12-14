module

public import ANNS.ChapterI.ManifoldSmoothWedge
public import ANNS.ChapterI.DistributionExtension

/-! # I.8.22: wedge of a smooth scalar form with an arbitrary current

The LF operator uses actual tangent forms and preserves compact supports.
The transpose includes ANNS's sign (-1)^(p*k), where p is the smooth form
degree and k is the current degree. No wedge of two arbitrary currents is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p q : ℕ}
    (α : Section (E := E) (M := M) p)
    (hα : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) α) (A.chart j).target)

local instance instManifoldWedgeCurrents1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldWedgeCurrents2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldWedgeCurrents3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldWedgeCurrents4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def supportedWedge (S : Set M) :
    (A.formCover (Fin q)).supported S →L[ℂ] (A.formCover (Fin (p+q))).supported S :=
  ((smoothWedgeCLM A α hα).comp ((A.formCover (Fin q)).supported S).subtypeL).codRestrict
    ((A.formCover (Fin (p+q))).supported S) (fun f ↦ smoothWedge_supported A α hα f.val f.property)

variable (K : CompactExhaustion M)

def testWedgeLM : (A.formCover (Fin q)).TestSpace K →ₗ[ℂ] (A.formCover (Fin (p+q))).TestSpace K where
  toFun f := ⟨smoothWedge A α hα f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact ⟨S,hS,smoothWedge_supported A α hα f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothWedgeLM A α hα).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothWedgeLM A α hα).map_smul z f.val)

def testWedge : (A.formCover (Fin q)).TestSpace K →L[ℂ] (A.formCover (Fin (p+q))).TestSpace K where
  toLinearMap := testWedgeLM A α hα K
  cont := by
    apply ((A.formCover (Fin q)).testSpace_continuous_iff K (testWedgeLM A α hα K)).mpr
    intro n
    have h := ((A.formCover (Fin (p+q))).stageInclusion K n).continuous.comp
      (supportedWedge (q := q) A α hα (K n)).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

theorem testWedge_scalarForm (f : (A.formCover (Fin q)).TestSpace K) :
    scalarForm A (testWedge A α hα K f).val=sectionWedge α (scalarForm A f.val) :=
  smoothWedge_scalarForm A α hα f.val

def currentWedge (k : ℕ) :
    StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin q)).TestSpace K) :=
  ((-1 : ℂ)^(p*k)) • Distribution.extend (testWedge A α hα K)

/-- The displayed ANNS formula, with current degree k (test degree q). -/
theorem currentWedge_apply (k : ℕ) (T : StrongDual ℂ ((A.formCover (Fin (p+q))).TestSpace K))
    (f : (A.formCover (Fin q)).TestSpace K) :
    currentWedge A α hα K k T f=(-1 : ℂ)^(p*k)*T (testWedge A α hα K f) := rfl

theorem testWedge_changeExhaustion (L : CompactExhaustion M) (f : (A.formCover (Fin q)).TestSpace K) :
    (A.formCover (Fin (p+q))).changeExhaustion K L (testWedge A α hα K f)=
      testWedge A α hα L ((A.formCover (Fin q)).changeExhaustion K L f) := by
  apply Subtype.ext
  rfl

end ANNS.ManifoldFormMaps
