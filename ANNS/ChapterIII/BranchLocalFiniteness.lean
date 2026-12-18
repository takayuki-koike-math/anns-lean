module

public import ANNS.ChapterIII.BranchAssignment

/-! # ANNS III.2.45. Local finiteness from open regular parts, without a global Stein argument -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem finite_near (h : IsComplexSpace R) (p : R.space) :
    ∃ U : Opens R.space, p ∈ U ∧
      {i | (family R i ∩ (U : Set R.space)).Nonempty} = {i | p ∈ family R i} ∧
      {i | p ∈ family R i}.Finite := by
  obtain ⟨I,hI,hp,he⟩ := finite_trace h p
  obtain ⟨V,hs,ho,hv⟩ := mem_nhds_iff.mp he
  have sub : {i | (family R i ∩ V).Nonempty} ⊆ I := by
    rintro i ⟨z,hz,hz'⟩
    obtain ⟨w,hw,hw'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      (ho.eventually_mem hz')).exists
    obtain ⟨j,hj,hjw⟩ := mem_iUnion₂.mp (hs hw')
    have hr := ((regular_inter h i).ge hw).2
    have hj' : w ∈ j.val := (regular_inter h j).le ⟨hjw,hr⟩
    have e : i = j := by_contra fun hn ↦ Set.disjoint_left.mp (piece_disjoint R hn) hw hj'
    exact e.symm ▸ hj
  have back : {i | p ∈ family R i} ⊆ {i | (family R i ∩ V).Nonempty} :=
    fun _ hi ↦ ⟨p,hi,hv⟩
  exact ⟨⟨V,ho⟩,hv,Subset.antisymm (fun i hi ↦ hp i (sub hi)) back,
    hI.subset (back.trans sub)⟩

theorem family_finite (h : IsComplexSpace R) : LocallyFinite (family R) := by
  intro p
  obtain ⟨U,hp,he,hf⟩ := finite_near h p
  exact ⟨U,U.isOpen.mem_nhds hp,he.symm ▸ hf⟩

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
