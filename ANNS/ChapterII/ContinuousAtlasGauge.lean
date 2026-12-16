module

public import ANNS.ChapterII.ContinuousAtlasEdges

/-! # ANNS II.3.86. Arbitrary changes of continuous trivializations

On a common refinement the Čech coboundary is ψⱼ / ψᵢ.
Thus g − g' is the coboundary of ψ exactly when g'ᵢⱼ = ψᵢ gᵢⱼ ψⱼ⁻¹.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

def vertex (t : A (sheaf X G) U 0) (i : ι) : X → G :=
  extend (point _ U t i le_rfl)

theorem vertex_delta (t : A (sheaf X G) U 0) (w : Fin 2 → ι) (x : meet U w) :
    ((d (sheaf X G) U 0 t w).val x).toMul = vertex t (w 1) x / vertex t (w 0) x := by
  obtain ⟨i,j,rfl⟩ : ∃ i j, w = ![i,j] := ⟨w 0,w 1,by funext k; fin_cases k <;> rfl⟩
  let W := meet U ![i,j]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  refine (congrArg (fun z : (continuousValues X (Additive G)).group W ↦ (z.val x).toMul)
    (OrderedCech.delta_zero (sheaf X G).obj U t i j f g)).trans ?_
  exact congrArg₂ (· / ·)
    (extend_eq (point _ U t j le_rfl) ⟨x.val,g x.property⟩).symm
    (extend_eq (point _ U t i le_rfl) ⟨x.val,f x.property⟩).symm

variable {c : Cocycle ι X G} {e : Cocycle κ X G} {W : τ → Opens X}

theorem cech_eq_iff (hw : iSup W = ⊤) (r : OrderedCech.Refinement (opens c) W)
    (s : OrderedCech.Refinement (opens e) W) :
    cech c = cech e ↔ ∃ t : A (sheaf X G) W 0, ∀ i j x, x ∈ W i → x ∈ W j →
      vertex t i x * c.transition (r.index i) (r.index j) x * (vertex t j x)⁻¹ =
        e.transition (s.index i) (s.index j) x := by
  unfold cech
  rw [← leg_apply _ _ _ hw r,← leg_apply _ _ _ hw s,
    (exercise_II_3_ii (sheaf X G) hw).eq_iff,cl_pull,cl_pull,cl_change]
  apply exists_congr
  intro t
  constructor
  · intro h i j x hi hj
    have hx : x ∈ meet W ![i,j] := by intro k; fin_cases k <;> assumption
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

theorem cech_eq_of_change (D : Change c e τ) (hD : D.Compatible) : cech c = cech e := by
  let W : τ → Opens X := fun i ↦ ⟨D.W i,D.opened i⟩
  have hw : iSup W = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr (D.cover x))
  let a : ∀ i, S (sheaf X G).obj (W i) :=
    fun i ↦ ⟨fun x ↦ Additive.ofMul (D.ψ i x.val),
      continuousOn_iff_continuous_domRestrict.mp (D.cont i)⟩
  let t := vertices (sheaf X G) a
  have ht (i : τ) (x : X) (h : x ∈ W i) : vertex t i x = D.ψ i x :=
    extend_eq (point _ W t i le_rfl) ⟨x,h⟩
  refine (cech_eq_iff hw ⟨D.l,D.left⟩ ⟨D.r,D.right⟩).mpr ⟨t,fun i j x hi hj ↦ ?_⟩
  rw [ht i x hi,ht j x hj]
  exact hD i j x hi hj

def common (c : Cocycle ι X G) (e : Cocycle κ X G) (p : ι × κ) :=
  opens c p.1 ⊓ opens e p.2

omit [IsTopologicalGroup G] in
theorem common_cover (c : Cocycle ι X G) (e : Cocycle κ X G) : iSup (common c e) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := c.cover x
  obtain ⟨j,hj⟩ := e.cover x
  exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩

theorem cech_eq_iff_gauge : cech c = cech e ↔ GaugeRelated c e := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (cech_eq_iff (common_cover c e) ⟨Prod.fst,fun _ ↦ inf_le_left⟩
      ⟨Prod.snd,fun _ ↦ inf_le_right⟩).mp h
    let D : Change c e (ι × κ) :=
      ⟨sets (common c e),fun p ↦ (common c e p).isOpen,covers (common_cover c e),Prod.fst,Prod.snd,
       fun _ ↦ Set.inter_subset_left,fun _ ↦ Set.inter_subset_right,vertex t,
       fun i ↦ extend_continuous (point _ _ t i le_rfl)⟩
    exact gauge_of_change D ht
  · rintro ⟨D,hD⟩
    exact cech_eq_of_change D hD

end ANNS.ChapterII.ContinuousAtlas
