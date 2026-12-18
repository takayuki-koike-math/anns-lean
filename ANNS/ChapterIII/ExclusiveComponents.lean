module

public import ANNS.ChapterIII.DivisorSupport
public import ANNS.ChapterIII.GlobalAnalyticIdentity

/-! # ANNS III.2.59. Points belonging to just one component are dense on that component -/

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

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

theorem locally_finite_union (h : IsComplexSpace R) {ι : Type} (S : ι → Set R.space)
    (hl : LocallyFinite S) (ha : ∀ i, AnalyticSubset R (S i)) :
    AnalyticSubset R (⋃ i, S i) := by
  apply Branches.analytic_all.mpr
  intro p
  have he : (⋃ i, S i) =ᶠ[𝓝 p] ⋃ i ∈ {j | p ∈ S j}, S i := by
    filter_upwards [hl.iInter_compl_mem_nhds (fun i ↦ analytic_closed (ha i)) p] with y hy
    simp only [mem_iUnion,exists_prop]
    refine ⟨fun ⟨i,hi⟩ ↦ ⟨i,?_,hi⟩,fun ⟨i,_,hi⟩ ↦ ⟨i,hi⟩⟩
    exact by_contra fun hn ↦ (mem_iInter₂.mp hy i hn) hi
  rw [setGerm_eq.mpr he]
  exact Branches.finite_union h p S (hl.point_finite p) fun i ↦ Branches.analytic_all.mp (ha i) p

theorem exclusive (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hb : B ∈ components R A) (hx : x ∈ B) {W : Set R.space} (hw : W ∈ 𝓝 x) :
    ∃ p ∈ W, p ∈ B ∧ setGerm R p A = setGerm R p B := by
  let I := {C : components R A // C.val ≠ B}
  let S : I → Set R.space := fun j ↦ j.val.val
  have hf : LocallyFinite S := (locally_finite h ha).comp_injective
    (show Function.Injective (Subtype.val : I → components R A) from Subtype.val_injective)
  have hs (i : I) : AnalyticSubset R (S i) := i.val.property.1.1
  let Z := ⋃ i, S i
  have hz := locally_finite_union h S hf hs
  have he : ¬ B ⊆ Z := by
    obtain ⟨p,hp,e⟩ := uncovered h ha hb
    intro hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hn hp)
    exact i.property (e _ i.val.property hi)
  have hc := hb.1.2.1.dense h hb.1.1 hz he
  obtain ⟨p,hp,hb',hn⟩ := (mem_closure_iff_nhds.mp (hc.ge hx)) W hw
  refine ⟨p,hp,hb',setGerm_eq.mpr ?_⟩
  filter_upwards [(analytic_closed hz).isOpen_compl.mem_nhds hn] with y hy
  refine ⟨fun h' ↦ ?_,fun h' ↦ hb.1.2.2 h'⟩
  obtain ⟨C,hC,hyC⟩ := mem_sUnion.mp ((cover h ha).ge h')
  by_cases e : C = B
  · exact e ▸ hyC
  exact False.elim (hy (mem_iUnion.mpr ⟨⟨⟨C,hC⟩,e⟩,hyC⟩))

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
