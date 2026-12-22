module

public import ANNS.ChapterIII.BlowupSequence
public import ANNS.ChapterIII.CuspBlowup

/-! # ANNS III.2.73. Plane charts with full target, their zero and their open embeddings. -/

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

/-- A chart whose inverse is defined on the entire coordinate plane. -/
structure Panel (M : Atlas X) where
  e : OpenPartialHomeomorph X (H 2)
  admitted : M.Admits ⟨2,e⟩
  full : e.target = univ

namespace Panel

def standard : Panel (plain 2) where
  e := OpenPartialHomeomorph.refl _
  admitted := admits_of_inverse _ (fun _ _ ↦ plain_iff.mpr analyticAt_id)
    (fun _ _ ↦ regular_plain.mpr (plain_iff.mpr analyticAt_id))
  full := rfl

variable (a : Panel M)

abbrev loc (z : H 2) : X := a.e.symm z
abbrev origin : X := a.loc 0

theorem target (z : H 2) : z ∈ a.e.target := a.full.symm ▸ mem_univ z

theorem back (z : H 2) : a.e (a.loc z) = z := a.e.right_inv (a.target z)
theorem mem (z : H 2) : a.loc z ∈ a.e.source := a.e.map_target (a.target z)

theorem inj : Function.Injective a.loc := Function.LeftInverse.injective a.back

theorem range_loc : range a.loc = a.e.source := by
  ext y
  exact ⟨fun ⟨z,hz⟩ ↦ hz ▸ a.mem z,fun hy ↦ ⟨a.e y,a.e.left_inv hy⟩⟩

def center : Center M a.origin 1 := ⟨a.e,a.admitted,a.mem 0,a.back 0⟩

theorem regular : (plain 2).Regular M a.loc :=
  fun z ↦ inverse_regular a.admitted (a.target z)

abbrev incl : (plain 2).object ⟶ M.object := Atlas.morphism a.regular

theorem embedding : Topology.IsOpenEmbedding a.loc := by
  have he := a.e.symm.isOpenEmbedding_restrict
  let j : H 2 → a.e.target := fun z ↦ ⟨z,a.target z⟩
  have hj : Topology.IsOpenEmbedding j := by
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_id.subtype_mk _
    · exact fun _ _ h ↦ congrArg Subtype.val h
    intro s hs
    have h : j '' s = Subtype.val ⁻¹' s := by
      ext x
      exact ⟨fun ⟨z,hz,eq⟩ ↦ eq ▸ hz,fun hx ↦ ⟨x.val,hx,rfl⟩⟩
    rw [h]
    exact hs.preimage continuous_subtypeVal
  exact he.comp hj

instance open_incl : LocallyRingedSpace.IsOpenImmersion a.incl.val := by
  apply immersion a.regular a.embedding
  intro z g hg
  apply (good_iff a.admitted (a.mem z)).mpr
  change AnalyticAt ℂ (g ∘ a.e.symm) (a.e (a.loc z))
  rw [a.back]
  exact plain_iff.mp hg

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
