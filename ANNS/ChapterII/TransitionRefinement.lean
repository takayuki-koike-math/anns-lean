module

public import ANNS.ChapterII.TransitionGauge

/-! # II.3.85. Comparison of changes of flat frames on a common refinement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

namespace FlatClass
open scoped Classical
variable {ι κ τ : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    {V : τ → Opens X} {c : Cocycle ι X G} {e : Cocycle κ X G}
    (hc : c.IsFlat) (he : e.IsFlat)

theorem cech_eq_iff (hv : iSup V = ⊤) (r : OrderedCech.Refinement (family c) V)
    (s : OrderedCech.Refinement (family e) V) :
    cech c hc = cech e he ↔
    ∃ t : A (sheaf X G) V 0, ∀ i j x, x ∈ V i → x ∈ V j →
      vertex t i x * c.transition (r.index i) (r.index j) x * (vertex t j x)⁻¹ =
        e.transition (s.index i) (s.index j) x := by
  unfold cech
  rw [← leg_apply _ _ _ hv r, ← leg_apply _ _ _ hv s,
    (exercise_II_3_ii (sheaf X G) hv).eq_iff,cl_pull,cl_pull,cl_change]
  apply exists_congr
  intro t
  constructor
  · intro h i j x hi hj
    have hx : x ∈ meet V ![i,j] := by
      intro k
      fin_cases k
      · exact hi
      · exact hj
    have H := vertex_delta t ![i,j] ⟨x,hx⟩
    rw [h] at H
    change c.transition (r.index i) (r.index j) x / e.transition (s.index i) (s.index j) x =
      vertex t j x / vertex t i x at H
    rw [mul_inv_eq_iff_eq_mul,mul_comm (vertex _ _ _),mul_comm (e.transition _ _ _)]
    exact div_eq_div_iff_mul_eq_mul.mp H
  · intro h
    funext w
    apply Subtype.ext
    funext x
    apply Additive.toMul.injective
    refine (vertex_delta t w x).trans ?_
    have H := h (w 0) (w 1) x (x.property 0) (x.property 1)
    rw [mul_inv_eq_iff_eq_mul,mul_comm (vertex _ _ _),mul_comm (e.transition _ _ _)] at H
    exact (div_eq_div_iff_mul_eq_mul.mpr H).symm

theorem cech_eq_of_change (D : Change c e τ) (hD : D.Compatible)
    (hl : Flat.LocallyConstant c e D) : cech c hc = cech e he := by
  let V : τ → Opens X := fun i ↦ ⟨D.W i,D.opened i⟩
  have hv : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (D.cover x))
  let t : A (sheaf X G) V 0 := fun w ↦
    ⟨fun x ↦ Additive.ofMul (D.ψ (w 0) x.val),
      ((hl _).comp Additive.ofMul).comp_continuous (show Continuous
        (fun x : meet V w ↦ (⟨x.val,x.property 0⟩ : D.W (w 0)))
        from continuous_subtypeVal.subtype_mk _)⟩
  have ht (i : τ) (x : X) (h : x ∈ V i) : vertex t i x = D.ψ i x :=
    vertex_eq t i ⟨x,h⟩
  refine (cech_eq_iff hc he hv ⟨D.l,D.left⟩ ⟨D.r,D.right⟩).mpr
    ⟨t,fun i j x hi hj ↦ ?_⟩
  rw [ht i x hi,ht j x hj]
  exact hD i j x hi hj

theorem change_of_cech_eq (h : cech c hc = cech e he) :
    ∃ D : Change c e (ι × κ), D.Compatible ∧ Flat.LocallyConstant c e D := by
  let V (p : ι × κ) := family c p.1 ⊓ family e p.2
  have hV (x : X) : ∃ p, x ∈ V p := by
    obtain ⟨i,hi⟩ := c.cover x
    obtain ⟨j,hj⟩ := e.cover x
    exact ⟨(i,j),hi,hj⟩
  have hv : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (hV x))
  obtain ⟨t,ht⟩ := (cech_eq_iff hc he hv ⟨Prod.fst,fun _ ↦ inf_le_left⟩
    ⟨Prod.snd,fun _ ↦ inf_le_right⟩).mp h
  let D : Change c e (ι × κ) := ⟨sets V,fun i ↦ (V i).isOpen,hV,Prod.fst,Prod.snd,
    fun _ ↦ Set.inter_subset_left,fun _ ↦ Set.inter_subset_right,vertex t,
    fun i ↦ continuousOn_iff_continuous_domRestrict.mpr (vertex_local t i).continuous⟩
  exact ⟨D,ht,vertex_local t⟩

end FlatClass
end ANNS.ChapterII.Transition
