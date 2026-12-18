module

public import ANNS.ChapterIII.ChartProbe

/-! # ANNS III.2.70. A holomorphic lift of every radial germ through the exceptional divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas Oka ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {D W : Opens X}

open PointBlowup

def fiberRay (w : Model n) (t : ℂ) : Model n :=
  Tautological.insert (basis n) w.proj (t • Tautological.beta (basis n) w)
    (w.proj.submodule.smul_mem t (Tautological.incident (basis n) w))

theorem beta_ray (w : Model n) (t : ℂ) :
    Tautological.beta (basis n) (fiberRay w t) = ray (Tautological.beta (basis n) w) t := rfl

theorem ray_regular (w : Model n) : Atlas.line.Regular (modelAtlas n) (fiberRay w) := by
  intro t
  apply (Tautological.regular_iff (basis n)).mpr
  constructor
  · let L := ProjectiveAtlas.atlas (basis n)
    change Atlas.line.RegularAt L (fun _ ↦ w.proj) t
    exact (regularAt_iff (A := Atlas.line) (F := fun _ ↦ w.proj) (x := t)
      (L.admits_chart w.proj) (L.mem _)).mpr ⟨continuousAt_const,fun _ ↦ good_const _⟩
  exact (line_good.mpr (analyticAt_id (𝕜 := ℂ) (z := t))).smul
    (good_const (Tautological.beta (basis n) w))

variable (c : Center M p n) [T1Space X]

def arc (w : Model n) : ℂ → c.space := c.inner.symm ∘ fiberRay w

theorem down_arc (w : Model n) (t : ℂ) :
    c.proj (arc c w t) = c.e.symm (ray (Tautological.beta (basis n) w) t) :=
  c.proj_chart _

theorem arc_zero (w : Model n) : arc c w 0 ∈ c.divisor := by
  change c.proj (arc c w 0) = p
  rw [down_arc,ray_zero,c.origin]

theorem arc_regular (w : Model n) : Atlas.line.RegularAt c.atlas (arc c w) 0 := by
  have ht : fiberRay w 0 ∈ c.inner.target := by
    change Tautological.beta (basis n) (fiberRay w 0) ∈ c.e.target
    rw [beta_ray,ray_zero]
    exact c.target
  exact (c.inner_inv ht).comp (ray_regular w 0)

def probeArc (w : Model n) : TestMap c.atlas (arc c w 0) ℂ where
  fn := arc c w
  zero := rfl
  continuous := (arc_regular c w).1
  good _ h := line_good.mp (h.comp (arc_regular c w))

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
