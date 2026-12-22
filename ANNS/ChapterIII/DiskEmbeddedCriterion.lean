module

public import ANNS.ChapterIII.DiskSupportLift

/-! # ANNS III.2.88. Discharging the singular coordinate input. -/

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
set_option maxRecDepth 6100
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function
open scoped Topology ContDiff Classical
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials
open Plurisubharmonic.Space
variable {m n : ℕ} {D : Opens (H m)} {V : Opens (H n)}
    {R : LocRingSpC} {J : DefiningIdeal (model V)}
    {w : J.object.space → WithBot ℝ} {f : H n → WithBot ℝ} {x : H n} {p : J.object.space}

theorem weak_coord (hu : UpperSemicontinuous w) (hd : DiskTest J.object w) :
    Weak (Euclidean.ambient J.support) (readCoord J w) := by
  refine ⟨upper_coord hu,fun b => ⟨upper_cut (upper_coord hu) _,?_⟩⟩
  intro k U g ho hg hm
  have hp := pull_coord hu hd (D := ⟨U,ho⟩) hg hm
  apply ((constant U (↑b)).max hp ho).congr ho
  exact fun z _ => (coe_cut b (readCoord J w) (g z)).symm

def inclusion (J : DefiningIdeal (model V)) : J.object ⟶ (Atlas.plain n).object :=
  J.inclusionMap ≫ Atlas.morphism
    (show (Atlas.domain V).Regular (Atlas.plain n) Subtype.val from
      fun p => Atlas.regular_plain.mpr (Atlas.domain_val V p))

theorem restrict_coord (hc : J.IsCoherent) (p : J.object.space)
    (hp : PS f (coord J p)) (he : ∀ᶠ z in 𝓝 (coord J p),
      z ∈ Euclidean.ambient J.support → f z = readCoord J w z) :
    PshAt (base (J.model_space hc)) w p := by
  obtain ⟨U,ho,hx,hp⟩ := hp
  have ha : (Atlas.plain n).PshOn f U := fun _ hz => ⟨U,ho,hz,hp⟩
  have ht := Atlas.space_psh.mpr ha
  have h := pull_at (x := p) (ht := example_2_31_i (Atlas.plain n).manifold)
    (J.model_space hc) stable_ps (inclusion J) (w := f) (ht _ hx)
  apply h.congr
  filter_upwards [(coord_embedding J).continuous.continuousAt.eventually he] with y hy
  exact (hy (coord_mem y)).trans (read_coord w y)

/-- The embedded case, with no smoothness or reduction hypothesis on the target. -/
theorem quotient (hc : J.IsCoherent) (p : J.object.space)
    (hu : UpperSemicontinuous w) (hd : DiskTest J.object w) :
    PshAt (base (J.model_space hc)) w p := by
  obtain ⟨f,hf,he⟩ := local_extension (coord_analytic hc p) (weak_coord hu hd)
  exact restrict_coord hc p hf he

theorem singular_disk_input : SingularDiskInput :=
  fun _ hc _ p _ _ hu hd => quotient hc p hu hd

end ANNS.ChapterIII.DiskExtension
