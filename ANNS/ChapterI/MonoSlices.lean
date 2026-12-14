module

public import ANNS.ChapterI.MonoCocycle
public import Mathlib.Analysis.Convex.Contractible

/-! # Path segments and concatenation in the fundamental groupoid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open AlgebraicTopology Path.Homotopic.Quotient
open scoped unitInterval
variable {X ι : Type*} [TopologicalSpace X] {b x y z : X}

theorem interval_join {s t : I} (h : s ≤ t) : JoinedIn (Icc s t) s t := by
  have hp : IsPathConnected (Icc (s : ℝ) t) :=
    (convex_Icc _ _).isPathConnected ⟨s, le_rfl,h⟩
  obtain ⟨p,hp'⟩ := hp.joinedIn _ ⟨le_rfl,h⟩ _ ⟨h,le_rfl⟩
  refine ⟨⟨⟨fun u ↦ ⟨p u, s.property.1.trans (hp' u).1,
    (hp' u).2.trans t.property.2⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩,fun u ↦ hp' u⟩

local instance interval_contractible : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)

def slice (γ : Path x y) (s t : I) : Paths (γ s) (γ t) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map γ.toContinuousMap

theorem slice_eq (γ : Path x y) {s t : I} (p : Path s t) :
    slice γ s t = Path.Homotopic.Quotient.mk (p.map γ.continuous) := by
  unfold slice
  rw [mk_map p γ.toContinuousMap]
  exact congrArg (fun q : Paths s t ↦ q.map γ.toContinuousMap) (Subsingleton.elim _ _)

theorem slice_trans (γ : Path x y) (s t u : I) :
    (slice γ s t).trans (slice γ t u) = slice γ s u := by
  unfold slice
  rw [← map_trans]
  exact congrArg (fun q : Paths s u ↦ q.map γ.toContinuousMap) (Subsingleton.elim _ _)

theorem slice_refl (γ : Path x y) (s : I) :
    slice γ s s = Path.Homotopic.Quotient.refl (γ s) := by
  rw [slice_eq γ (Path.refl s)]
  rfl

theorem slice_full (γ : Path x y) : slice γ 0 1 =
    Path.Homotopic.Quotient.mk (γ.cast γ.source γ.target) :=
  slice_eq γ (⟨ContinuousMap.id I,rfl,rfl⟩ : Path (0:I) 1)

namespace PathAtlas
variable (T : PathAtlas b ι)

theorem leg_cast (i j : ι) (γ : Path x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    T.leg i j (Path.Homotopic.Quotient.mk (γ.cast hx hy)) =
      T.leg i j (Path.Homotopic.Quotient.mk γ) := by subst x' y'; rfl

theorem leg_slice (i : ι) (γ : Path x y) {s t : I} (h : s ≤ t)
    (hs : MapsTo γ (Icc s t) (T.U i)) :
    T.leg i i (slice γ s t) = 1 := by
  obtain ⟨p,hp⟩ := interval_join h
  rw [slice_eq γ p]
  exact T.leg_same _ _ (fun u ↦ hs (hp u))

end PathAtlas

end ANNS.CousinData.Flat
