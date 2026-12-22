module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! # Constant finite fibers of an open and closed map -/

@[expose] public section

open Set Function Topology

namespace ANNS.ChapterIII.Triangulations.FiniteLift

/-- Near a given fiber, openness supplies at least one point of each
nearby fiber in every chosen sheet. Equality of the finite cardinalities
forces uniqueness there. Closedness then gives the covering property. -/
theorem covering_of_constant_fibers {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {p : X → Y} (hc : Continuous p)
    (ho : IsOpenMap p) (hd : IsClosedMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (he : ∀ y z : Y, Nat.card ↥(p ⁻¹' {y}) = Nat.card ↥(p ⁻¹' {z})) :
    IsCoveringMap p := by
  classical
  have localHomeo : IsLocalHomeomorph p := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    let F := p ⁻¹' {p x}
    let _ : Finite F := (hf (p x)).to_subtype
    obtain ⟨N,hN,dis⟩ := (hf (p x)).t2_separation
    let B := ⋂ i : F, p '' N i.val
    have oB : IsOpen B := isOpen_iInter_of_finite fun i => ho _ (hN i.val).2
    have hx : p x ∈ B := mem_iInter.mpr fun i => ⟨i.val,(hN i.val).1,i.property⟩
    let U := N x ∩ p ⁻¹' B
    have oU : IsOpen U := (hN x).2.inter (oB.preimage hc)
    have inj : InjOn p U := by
      intro a ha b hb e
      have hits (i : F) : ∃ w ∈ N i.val, p w = p a :=
        mem_iInter.mp (show p a ∈ B from ha.2) i
      let f (i : F) := (hits i).choose
      have mem (i : F) : f i ∈ N i.val := (hits i).choose_spec.1
      have hi : Injective f := by
        intro i j eq
        exact Subtype.ext (dis.elim_set i.property j.property (f i) (mem i)
          (by rw [eq]; exact mem j))
      have all : range f = p ⁻¹' {p a} := by
        refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hf (p a))
        · exact range_subset_iff.mpr fun i => (hits i).choose_spec.2
        rw [Set.ncard_range_of_injective hi]
        exact (he (p a) (p x)).le
      obtain ⟨i,hi'⟩ := all.ge (show a ∈ p ⁻¹' {p a} from rfl)
      obtain ⟨j,hj'⟩ := all.ge (show b ∈ p ⁻¹' {p a} from e.symm)
      have ix : i.val = x := dis.elim_set i.property (show x ∈ F from rfl) a
        (hi' ▸ mem i) ha.1
      have jx : j.val = x := dis.elim_set j.property (show x ∈ F from rfl) b
        (hj' ▸ mem j) hb.1
      exact hi'.symm.trans ((congrArg f (Subtype.ext (ix.trans jx.symm))).trans hj')
    exact ⟨U,oU.mem_nhds ⟨(hN x).1,hx⟩,IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hc.comp continuous_subtypeVal) (injOn_iff_injective.mp inj)
      (ho.comp oU.isOpenMap_subtypeVal)⟩
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hd.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => hf y)
      localHomeo.isLocalHomeomorphOn)

end ANNS.ChapterIII.Triangulations.FiniteLift
