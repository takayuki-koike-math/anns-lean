module

public import ANNS.ChapterII.FlatExtensionBundle
public import Mathlib.Topology.Homotopy.Lifting

/-! # II.3.117. Comparing lifts along a path in a discrete torsor -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
open Topology Filter unitInterval

namespace Transport

variable {ι G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (c : Cocycle ι X G)

abbrev Space := c.TotalSpace (F := G)
abbrev base := c.projection (F := G)
def coord (i : ι) (z : Space c) : G := (c.localTrivialization i z).2

theorem coord_cont (i : ι) (z : Space c) (hz : base c z ∈ c.U i) :
    ContinuousAt (coord c i) z :=
  ((c.localTrivialization i).continuousAt ((c.localTrivialization i).mem_source.mpr hz)).snd

def ratio (x y : Space c) : G :=
  let i := (c.cover (base c x)).choose
  (coord c i x)⁻¹ * coord c i y

theorem ratio_eq (x y : Space c) (he : base c x = base c y) (i : ι)
    (hi : base c x ∈ c.U i) :
    ratio c x y = (coord c i x)⁻¹ * coord c i y := by
  let j := (c.cover (base c x)).choose
  have hj : base c x ∈ c.U j := (c.cover (base c x)).choose_spec
  have hx : coord c j x = c.transition j i (base c x) * coord c i x :=
    c.coordinate_change j i x hj hi
  have hy : coord c j y = c.transition j i (base c y) * coord c i y :=
    c.coordinate_change j i y (show base c y ∈ c.U j from he ▸ hj)
      (show base c y ∈ c.U i from he ▸ hi)
  change (coord c j x)⁻¹ * coord c j y = _
  rw [hx,hy,he,mul_inv_rev, mul_assoc,inv_mul_cancel_left]

theorem coord_constant (a : C(I,Space c)) (i : ι) (t : I)
    (ht : base c (a t) ∈ c.U i) :
    ∀ᶠ s in 𝓝 t, coord c i (a s) = coord c i (a t) :=
  ((coord_cont c i _ ht).comp a.continuous.continuousAt)
    ((isOpen_discrete {coord c i (a t)}).mem_nhds rfl)

theorem ratio_constant (a b : C(I,Space c)) (he : ∀ t, base c (a t) = base c (b t)) :
    ratio c (a 0) (b 0) = ratio c (a 1) (b 1) := by
  have hl : IsLocallyConstant (fun t ↦ ratio c (a t) (b t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨i,hi⟩ := c.cover (base c (a t))
    have hm : ∀ᶠ s in 𝓝 t, base c (a s) ∈ c.U i :=
      ((c.continuous_projection.comp a.continuous).continuousAt) ((c.isOpen_U i).mem_nhds hi)
    filter_upwards [hm,coord_constant c a i t hi,coord_constant c b i t ((he t) ▸ hi)]
      with s hs ha hb
    rw [ratio_eq c _ _ (he s) i hs,ratio_eq c _ _ (he t) i hi,ha,hb]
  exact hl.apply_eq_of_preconnectedSpace 0 1

end Transport

end Extension
end FlatClass
end ANNS.ChapterII.Transition
