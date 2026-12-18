module

public import ANNS.ChapterIII.PlaneChart

/-! # ANNS III.2.73. The two full affine charts of the point blow-up above a plane chart. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open ANNS.Projective ProjectiveAtlas Tautological

variable (a : Panel M) [T1Space X]

abbrev up : Atlas a.center.space := a.center.atlas
abbrev down : a.up.object ⟶ M.object := a.center.morphism

theorem inner_target (w : Model 1) : w ∈ a.center.inner.target :=
  a.target (beta (basis 1) w)

def raw (i : Fin 2) : Panel a.up where
  e := a.center.inner.trans (coord (basis 1) (frame (basis 1) i))
  admitted := by
    apply admits_of_inverse
    · intro z hz
      exact (good_read _ _ hz.2).comp (a.center.inner_hol hz.1)
    intro z _
    exact (a.center.inner_inv (a.inner_target _)).comp (regular_write _ _ z)
  full := by
    rw [OpenPartialHomeomorph.trans_target]
    exact eq_univ_of_forall fun z ↦ ⟨mem_univ _,a.inner_target _⟩

def flip : H 2 ≃ₜ H 2 where
  toFun z j := z (Equiv.swap 0 1 j)
  invFun z j := z (Equiv.swap 0 1 j)
  left_inv z := funext fun _ ↦ by simp
  right_inv z := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

theorem analytic_flip (z : H 2) : AnalyticAt ℂ flip z :=
  plain_iff.mp (good_pi.mpr fun j ↦
    plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord (Equiv.swap 0 1 j) z))

def swap (b : Panel M) : Panel M where
  e := b.e.trans flip.toOpenPartialHomeomorph
  admitted := b.admitted.post (fun _ _ ↦ analytic_flip _) (fun _ _ ↦ analytic_flip _)
  full := by
    rw [OpenPartialHomeomorph.trans_target,b.full,preimage_univ,inter_univ]
    rfl

def first : Panel a.up := (a.raw 0).swap
def second : Panel a.up := a.raw 1

theorem cover {z : a.center.space} (hz : a.center.proj z ∈ a.e.source) :
    z ∈ a.first.e.source ∨ z ∈ a.second.e.source := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis 1) (a.center.inner z).proj
  have he : z ∈ (a.raw i).e.source := ⟨hz,hi⟩
  fin_cases i
  · exact Or.inl ⟨he,mem_univ _⟩
  exact Or.inr he

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
