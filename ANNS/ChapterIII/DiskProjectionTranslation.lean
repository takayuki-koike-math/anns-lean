module

public import ANNS.ChapterIII.DiskFiniteProjection
public import ANNS.ChapterIII.TranslatingSheets

/-! # ANNS III.2.88. Transport of local finite projections from the origin. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
namespace Piece
variable {P : Piece n} {y : P.Base}

variable (P : Piece n) (x : H n)

def moved : Set (H n) := (fun z => z - x) ⁻¹' P.Z

def projectAt (z : H n) := P.π (z-x)

theorem translated_fiber (y : P.Base) :
    Points (P.projectAt x) (P.moved x) y = (fun z => z+x) '' P.fiber y := by
  ext z
  exact ⟨fun h => ⟨z-x,h,sub_add_cancel _ _⟩,by
    rintro ⟨w,h,rfl⟩
    simpa only [Points,moved,projectAt,Set.mem_ofPred_eq,Set.mem_preimage,add_sub_cancel_right]
      using h⟩

theorem translated_finite (y : P.Base) (hy : y ∈ P.D) :
    FiniteAt (P.projectAt x) (P.moved x) y := by
  have h := P.data.finite y hy
  refine ⟨by rw [translated_fiber];exact h.finite.image _,?_,?_,?_⟩
  · intro F hF
    have hc : ∀ a ∈ P.fiber y, ∀ᶠ z in 𝓝 a, F (z+x) := by
      intro a ha
      exact (continuousAt_id.add continuousAt_const).eventually
        (hF (a+x) (by rw [translated_fiber];exact mem_image_of_mem _ ha))
    filter_upwards [h.closed hc] with w hw z hz
    rw [translated_fiber] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    exact hw a ha
  · exact fun z hz => AnalyticSetAt.pullback (fun a => a-x)
      (analyticAt_id.sub analyticAt_const) (h.space (z-x) hz)
  exact fun z hz => (h.hol (z-x) hz).comp (f := fun y => y-x) (analyticAt_id.sub analyticAt_const)

theorem translated_data : ProjectionData (P.projectAt x) (P.moved x) P.D P.d := by
  refine ⟨P.data.base,P.data.analytic,P.translated_finite x,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := P.data.onto hy
    exact ⟨z+x,by simpa [moved] using hz,by simp [projectAt]⟩
  · intro y hy z hz
    rw [translated_fiber] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    intro h
    apply P.data.dense y hy a ha
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually h] with w hw hw'
    apply hw
    simpa only [Oka.Third.patch,moved,projectAt,Set.mem_ofPred_eq,Set.mem_preimage,
      Pi.add_apply,id_eq,add_sub_cancel_right] using hw'
  intro y hy z hz
  rw [translated_fiber] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  have he : centered (P.moved x) x = P.Z := by ext; simp [moved,centered]
  have hs : LocalSheet P.π (centered (P.moved x) x) a := he.symm ▸ P.data.sheet y hy a ha
  exact hs.translate

def translate : Piece n where
  dim := P.dim
  q := P.q
  Z := P.moved x
  π := P.projectAt x
  D := P.D
  d := P.d
  data := P.translated_data x
  pos := P.pos
  degree y hy := by
    rw [translated_fiber,Set.ncard_image_of_injective _ (add_left_injective x)]
    exact P.degree y hy

theorem Single.translate {P : Piece n} (h : P.Single 0) (p : H n) :
    (P.translate p).Single p := by
  have he : P.projectAt p p = P.π 0 := by simp [projectAt]
  refine ⟨?_,?_,?_⟩
  · exact (show p ∈ P.moved p from by simpa [moved] using h.mem)
  · exact (show P.projectAt p p ∈ P.D from he.symm ▸ h.base)
  intro z hz
  change z ∈ Points (P.projectAt p) (P.moved p) (P.projectAt p p) at hz
  rwa [he,translated_fiber,h.only,image_singleton,zero_add,mem_singleton_iff] at hz

end Piece

end ANNS.ChapterIII.DiskExtension

