module

public import ANNS.ChapterIII.PshDiskDomain

/-! # ANNS III.2.88. Maps from the same unit disk as in III.2.23, and factorization through the reduction. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open ANNS.OneVariable Tangent Metric

abbrev Disk (R : LocRingSpC) := diskAtlas.object ⟶ R

def DiskTest (R : LocRingSpC) (u : R.space → WithBot ℝ) : Prop :=
  ∀ f : Disk R, SubharmonicOn (Atlas.readOpen disk (u ∘ f.val.base)) (ball 0 1)

theorem disk_factor (f : Disk R) : ∃! g : Disk (object R),g ≫ inclusion R = f :=
  universal (Components.manifold_reduced diskAtlas.manifold) f

def disk_equiv (R : LocRingSpC) : Disk (object R) ≃ Disk R where
  toFun g := g ≫ inclusion R
  invFun f := descend (Components.manifold_reduced diskAtlas.manifold) f
  left_inv g := by
    apply (cancel_mono (inclusion R)).mp
    exact descend_comp _ _
  right_inv f := descend_comp _ f

theorem disk_test_reduction :
    DiskTest R u ↔ DiskTest (object R) (u ∘ topology R) := by
  refine ⟨fun h f ↦ h (f ≫ inclusion R),?_⟩
  intro h f
  obtain ⟨g,rfl,_⟩ := disk_factor f
  exact h g

theorem DiskTest.comp (hu : DiskTest R u) (f : T ⟶ R) :
    DiskTest T (u ∘ f.val.base) :=
  fun g ↦ hu (g ≫ f)

theorem disk_necessary (hu : PshOn (base h) u univ) : DiskTest R u := by
  intro f
  have hp := pull_psh (example_2_31_i diskAtlas.manifold) f hu (mapsTo_univ _ univ)
  exact Atlas.disk_subharmonic (Atlas.space_psh.mp hp)

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
