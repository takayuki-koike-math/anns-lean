module

public import ANNS.ChapterIII.TwoLocalFrames

/-! # ANNS III.2.25. The transition from the w-frame to the z-frame is well defined and continuous -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass

namespace PairFrames

variable {c : Data ι} (f : PairFrames c)

def ratio (z : Ann) :=
  let x := annulusMap z
  let a := (c.cover x).choose
  f.read 1 a x / f.read 0 a x

theorem ratio_eq (z : Ann) {a : ι} (ha : annulusMap z ∈ c.U a) :
    f.ratio z = f.read 1 a (annulusMap z) / f.read 0 a (annulusMap z) := by
  let x := annulusMap z
  let b := (c.cover x).choose
  have hb : x ∈ c.U b := (c.cover x).choose_spec
  rw [← f.relate 1 b a _ (annulus_small _ z) hb ha,← f.relate 0 b a _ (annulus_small _ z) hb ha,
    mul_div_mul_right_eq_div]
  rfl

theorem ratio_cont : Continuous f.ratio := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨a,ha⟩ := c.cover (annulusMap z)
  have hc (i : Fin 2) : ContinuousAt (f.read i a ∘ annulusMap) z :=
    ((f.cont i a).continuousAt
      (((small i).isOpen.inter (c.isOpen_U a)).mem_nhds ⟨annulus_small i z,ha⟩)).comp
        annulusMap_cont.continuousAt
  apply ((hc 1).mul (hc 0).inv).congr_of_eventuallyEq
  filter_upwards [annulusMap_cont.continuousAt.eventually ((c.isOpen_U a).eventually_mem ha)]
    with t ht
  rw [f.ratio_eq t ht,div_eq_mul_inv]
  rfl

def transition : WindMap := ⟨f.ratio,f.ratio_cont⟩

theorem read_overlap {x : Space 1} (hx : x ∈ overlap) {a : ι} (ha : x ∈ c.U a) :
    (clutch f.transition).transition 1 0 x = f.read 1 a x / f.read 0 a x := by
  let z := annulusHomeo.symm ⟨x,hx⟩
  have e : annulusMap z = x := congrArg Subtype.val (annulusHomeo.apply_symm_apply ⟨x,hx⟩)
  rw [← e,clutch_transition]
  exact f.ratio_eq z (by rwa [e])

theorem from_native (c : Data ι) (p : Fin 2 → ι) (hp : ∀ i, (small i : Set (Space 1)) ⊆ c.U (p i))
    (z : Ann) : (nativePair c p hp).transition z = c.transition (p 1) (p 0) (annulusMap z) := by
  have hx := hp 0 (annulus_small 0 z)
  refine ((nativePair c p hp).ratio_eq z hx).trans ?_
  change _ / c.transition (p 0) (p 0) _ = _
  rw [c.transition_self _ hx,div_one]
  rfl

end PairFrames


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
