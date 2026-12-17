module

public import ANNS.ChapterIII.ClutchingChern

/-! # ANNS III.2.25. Every continuous cocycle admits one frame on each of the two disks -/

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


abbrev Data (ι : Type) := Cocycle ι (Space 1) ℂˣ

/-- Read the old frames of c in a frame on each disk. -/
structure PairFrames (c : Data ι) where
  read : Fin 2 → ι → Space 1 → ℂˣ
  cont : ∀ i a, ContinuousOn (read i a) ((small i : Set (Space 1)) ∩ c.U a)
  relate : ∀ i a b x, x ∈ small i → x ∈ c.U a → x ∈ c.U b →
    read i a x * c.transition a b x = read i b x

abbrev toLine (i : Fin 2) : C(ℂ,Space 1) := ⟨affinePoint i,affine_cont i⟩

def planeFrame (c : Data ι) (i : Fin 2) :
    Splitting (X := TopCat.of ℂ) (c.pullback (toLine i)) :=
  (split_plane _).some

theorem chart_member {c : Data ι} {i : Fin 2} {a : ι} {x : Space 1}
    (hi : x ∈ small i) (ha : x ∈ c.U a) :
    coord i x ∈ (c.pullback (toLine i)).U a := by
  change affinePoint i (coord i x) ∈ c.U a
  rwa [affine_coord (i := i) hi.1]

def pairFrame (c : Data ι) : PairFrames c where
  read i a x := (planeFrame c i).value a (coord i x)
  cont i a := ((planeFrame c i).cont a).comp
    ((coord_cont i).mono (fun _ h ↦ h.1.1)) (fun _ h ↦ chart_member h.1 h.2)
  relate i a b x hi ha hb := by
    have h := (planeFrame c i).relation a b _ (chart_member hi ha) (chart_member hi hb)
    rw [Cocycle.pullback_transition,show toLine i (coord i x) = x from
      affine_coord (i := i) hi.1] at h
    exact h

def nativePair (c : Data ι) (p : Fin 2 → ι) (hp : ∀ i, (small i : Set (Space 1)) ⊆ c.U (p i)) :
    PairFrames c where
  read i := c.transition (p i)
  cont i a := (c.continuousOn_transition (p i) a).mono (fun _ h ↦ ⟨hp i h.1,h.2⟩)
  relate i a b x hi ha hb := c.cocycle (p i) a b x (hp i hi) ha hb


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
