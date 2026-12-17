module

public import ANNS.ChapterIII.ImplicitBlock

/-! # ANNS III.1, pp.369–370. The holomorphic implicit function as a unique local graph -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Implicit

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

variable {P : E × F → F} {a : E} {b : F} {D : Set (E × F)}

/-- In the cylinder all zeros, and only the zeros, lie on the graph. -/
structure Graph (P : E × F → F) (D : Set (E × F)) (a : E) (b : F)
    (U : Set E) (V : Set F) (g : E → F) : Prop where
  open_left : IsOpen U
  open_right : IsOpen V
  left : a ∈ U
  right : b ∈ V
  subset : U ×ˢ V ⊆ D
  analytic : AnalyticOnNhd ℂ g U
  maps : MapsTo g U V
  base : g a = b
  iff_graph : ∀ z ∈ U, ∀ w ∈ V, P (z,w) = 0 ↔ w = g z

theorem Graph.unique {g r : E → F} (h : Graph P D a b U V g)
    (hr : MapsTo r U V) (h0 : ∀ z ∈ U, P (z,r z) = 0) : EqOn r g U :=
  fun z hz ↦ (h.iff_graph z hz _ (hr hz)).mp (h0 z hz)

theorem graph_of_block {S T : Set (E × F)} {r : E × F → E × F}
    (h : Biholomorphic (block P) r S T) (hp : (a,b) ∈ S) (hS : S ⊆ D)
    (h0 : P (a,b) = 0) : ∃ U V g, Graph P D a b U V g := by
  obtain ⟨A,B,ho,ha,hv,hb,hAB⟩ := mem_nhds_prod_iff'.mp (h.source.mem_nhds hp)
  let q : E → E × F := fun z ↦ (z,0)
  let g : E → F := fun z ↦ (r (q z)).2
  have hqa : q a = block P (a,b) := Prod.ext rfl h0.symm
  have hra : r (q a) = (a,b) := by rw [hqa,h.left hp]
  have hga : g a = b := congrArg Prod.snd hra
  have ht : q a ∈ T := hqa.symm ▸ h.map hp
  have hq (z : E) : AnalyticAt ℂ q z := analyticAt_id.prod analyticAt_const
  have hg (z : E) (hz : q z ∈ T) : AnalyticAt ℂ g z :=
    ((ContinuousLinearMap.snd ℂ E F).analyticAt _).comp ((h.backward _ hz).comp (hq z))
  have hn : A ∩ q ⁻¹' T ∩ g ⁻¹' B ∈ 𝓝 a :=
    inter_mem (inter_mem (ho.mem_nhds ha)
      ((hq a).continuousAt.preimage_mem_nhds (h.target.mem_nhds ht)))
      ((hg a ht).continuousAt.preimage_mem_nhds (hv.mem_nhds (hga.symm ▸ hb)))
  obtain ⟨U,hU,hUo,hu⟩ := mem_nhds_iff.mp hn
  refine ⟨U,B,g,hUo,hv,hu,hb,?_,fun z hz ↦ hg z (hU hz).1.2,
    fun _ hz ↦ (hU hz).2,hga,?_⟩
  · exact fun _ h' ↦ hS (hAB ⟨(hU h'.1).1.1,h'.2⟩)
  · intro z hz w hw
    have ht' : q z ∈ T := (hU hz).1.2
    constructor
    · intro he
      have hp' : (z,w) ∈ S := hAB ⟨(hU hz).1.1,hw⟩
      have he' : block P (z,w) = q z := Prod.ext rfl he
      exact congrArg Prod.snd ((h.left hp').symm.trans (congrArg r he'))
    · rintro rfl
      have hx : (r (q z)).1 = z := congrArg Prod.fst (h.right ht')
      have he : r (q z) = (z,g z) := Prod.ext hx rfl
      have H := h.right ht'
      rw [he] at H
      exact congrArg Prod.snd H

theorem implicit_theorem {n m : ℕ} {P : H n × H m → H m} {D : Set (H n × H m)}
    {a : H n} {b : H m} (ho : IsOpen D) (hf : DifferentiableOn ℂ P D) (hp : (a,b) ∈ D)
    (h0 : P (a,b) = 0) (hd : (hol (fun w ↦ P (a,w)) b).det ≠ 0) :
    ∃ U V g, Graph P D a b U V g := by
  have h : AnalyticAt ℂ P (a,b) := Biholomorphic.analytic_map ho hf _ hp
  obtain ⟨r,S,T,hs,_,hsD,he⟩ := block_inverse (ho.mem_nhds hp) h
    ((Biholomorphic.det_bijective _ _).mp hd).1
  exact graph_of_block he hs hsD h0

end ANNS.ChapterIII.Implicit
