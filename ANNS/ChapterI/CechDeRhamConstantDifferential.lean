module

public import ANNS.ChapterI.CechDeRhamConstants

/-! # The vertical-edge identification respects the literal Cech differential

The alternating coboundary on nonempty tuples is complex linear. Its
constant-form inclusion commutes with the actual restrictions and signs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Topology Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms OpenFormRestriction

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def constantCoboundary (q : ℕ) : ConstantCochain (F := F) U q →ₗ[ℂ] ConstantCochain (F := F) U (q+1) where
  toFun := CechCochains.coboundary (fun i ↦ (U i : Set E)) F q
  map_add' := map_add _
  map_smul' z a := by
    funext t
    change CechCochains.coboundary (fun i ↦ (U i : Set E)) F q (z • a) t=
      z • CechCochains.coboundary (fun i ↦ (U i : Set E)) F q a t
    rw [CechCochains.coboundary_apply,CechCochains.coboundary_apply]
    simp only [Pi.smul_apply,Finset.smul_sum,smul_comm (_ : ℤ) (_ : ℂ)]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem constantCoboundary_square (q : ℕ) :
    (constantCoboundary (F := F) U (q+1)).comp (constantCoboundary U q)=0 := by
  apply LinearMap.ext
  exact CechCochains.coboundary_coboundary (fun i ↦ (U i : Set E)) F q

theorem restriction_constantForm (W V : Opens E) (h : W ≤ V) (a : F) :
    restriction W V h (constantForm V a)=constantForm W a := by
  apply ext_of_eqOn W
  intro x hx
  rw [restriction_apply W V h _ hx,constantForm,constantForm,
    pack_apply_mem V _ _ (h hx),pack_apply_mem W _ _ hx]

theorem constantCochain_coboundary (q : ℕ) (a : ConstantCochain (F := F) U q) :
    constantCochain U (q+1) (constantCoboundary U q a)=
      coboundary U 0 q (constantCochain U q a) := by
  funext t
  by_cases hn : ∃ x,∀ i,x ∈ U (t i)
  · let s : NonemptyTuple U (q+1) := ⟨t,hn⟩
    change constantCochain U (q+1) (constantCoboundary U q a) s.val=_
    rw [constantCochain_apply U (q+1) _ s,coboundary_apply]
    change constantForm (intersection U t)
      (CechCochains.coboundary (fun i ↦ (U i : Set E)) F q a s)=_
    rw [CechCochains.coboundary_apply]
    change constantFormLM (intersection U t) (∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      a (CechCochains.omitIndex (fun i ↦ (U i : Set E)) i s))=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    congr 1
    let si := CechCochains.omitIndex (fun i ↦ (U i : Set E)) i s
    have hci : constantCochain U q a (t ∘ i.succAbove)=constantForm (intersection U (t ∘ i.succAbove)) (a si) :=
      constantCochain_apply U q a si
    rw [hci,restriction_constantForm]
    rfl
  · apply ext_of_eqOn (intersection U t)
    intro x hx
    exact (hn ⟨x,hx⟩).elim

end ANNS.CechDeRham
