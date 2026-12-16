module

public import ANNS.ChapterII.FlatTransportIdentity
public import ANNS.ChapterI.CousinGauge

/-! # ANNS II.3.65, II.3.73, II.3.83. Local data for an isomorphism of parallel fibers along a continuous map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules FlatMaps
open Filter Topology
open scoped ContDiff Manifold

variable {J L R B : Type} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B} {f : N → M}

/-- One parallel matrix for each member of any common refinement. Neither
total representatives of the matrices off the cover nor choices of centers
are required to agree. -/
structure Charts (c : CousinData.Cocycle J M B) (d : CousinData.Cocycle L N B)
    (f : N → M) (R : Type) where
  V : R → Opens N
  covers : ∀ y, ∃ a, y ∈ V a
  source : R → J
  target : R → L
  left : ∀ a, ∀ y ∈ V a, f y ∈ c.U (source a)
  right : ∀ a, ∀ y ∈ V a, y ∈ d.U (target a)
  matrix : R → N → B
  locally : ∀ a, ∀ y ∈ V a, ∀ᶠ z in 𝓝 y, matrix a z = matrix a y
  compat : ∀ a b y, y ∈ V a → y ∈ V b →
    matrix a y * c.transition (source a) (source b) (f y) =
      d.transition (target a) (target b) y * matrix b y

namespace Charts

variable (T : Charts c d f R)

def fiber (y : N) : B :=
  let a := (T.covers y).choose
  d.transition (d.cover y).choose (T.target a) y * T.matrix a y *
    c.transition (T.source a) (c.cover (f y)).choose (f y)

theorem fiber_eq (a : R) {y : N} (ha : y ∈ T.V a) :
    T.fiber y =
      d.transition (d.cover y).choose (T.target a) y * T.matrix a y *
        c.transition (T.source a) (c.cover (f y)).choose (f y) := by
  let b := (T.covers y).choose
  have hb : y ∈ T.V b := (T.covers y).choose_spec
  unfold fiber
  dsimp only
  rw [← d.cocycle _ (T.target a) (T.target b) y (d.cover y).choose_spec
        (T.right a y ha) (T.right b y hb),mul_assoc _ _ (T.matrix b y),
    ← T.compat a b y ha hb,← mul_assoc,mul_assoc _ (c.transition _ _ _),
    c.cocycle _ _ _ _ (T.left a y ha) (T.left b y hb) (c.cover (f y)).choose_spec]

theorem relative (i : J) (j : L) (a : R) {y : N} (ha : y ∈ T.V a)
    (hi : f y ∈ c.U i) (hj : y ∈ d.U j) :
    change c d f T.fiber i j y =
      d.transition j (T.target a) y * T.matrix a y * c.transition (T.source a) i (f y) := by
  unfold change
  rw [T.fiber_eq a ha,← mul_assoc,← mul_assoc,d.cocycle _ _ _ y hj
    (d.cover y).choose_spec (T.right a y ha),mul_assoc,
    c.cocycle _ _ _ _ (T.left a y ha) (c.cover (f y)).choose_spec hi]

end Charts

end ANNS.ChapterII.LocalDeRham.Change
