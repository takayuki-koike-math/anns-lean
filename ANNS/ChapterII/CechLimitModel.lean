module

public import ANNS.ChapterII.CompactFrechetTransport
public import ANNS.ChapterI.StrictLFComplete

/-! # ANNS II.3.118. A complex seminorm may be tested on the given stages. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures


/-- The topology of just one seminorm is allowed to be non-Hausdorff. -/
def Model (_p : Seminorm ℂ E) := E

variable (p : Seminorm ℂ E)

instance : AddCommGroup (Model p) := inferInstanceAs (AddCommGroup E)
instance : Module ℂ (Model p) := inferInstanceAs (Module ℂ E)
instance : SeminormedAddCommGroup (Model p) := p.toAddGroupSeminorm.toSeminormedAddCommGroup
instance : NormedSpace ℂ (Model p) where
  norm_smul_le c x := (map_smul_eq_mul p c x).le

def toModel : E →ₗ[ℂ] Model p := LinearMap.id

omit [TopologicalSpace E] [PolynormableSpace ℂ E] in
theorem norm_toModel (x : E) : ‖toModel p x‖ = p x := rfl

theorem continuous_seminorm (hp : ∀ i, Continuous (p ∘ P.embed i)) : Continuous p := by
  have h : Continuous (toModel p) := by
    apply (P.final _).mpr
    intro i
    have := (P.frechet i).uniform
    apply continuous_of_continuousAt_zero ((toModel p).comp (P.embed i))
    rw [ContinuousAt,map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def,map_zero,LinearMap.comp_apply,norm_toModel] using (hp i).tendsto 0
  exact h.norm.congr (norm_toModel p)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
