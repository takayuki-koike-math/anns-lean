module

public import ANNSUeda.Boxes

/-! # ANNS IV.8.13. The connected zero leaf as a plaque equivalence class. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

open Metric Ueda.Extension
namespace Boxes
variable {S : Cover C J Ω} (F : Boxes S L)

theorem disk (i : L) (t : ℂ) (h : (F.plaque i t).Nonempty) :
    IsPathConnected (F.plaque i t) := by
  let P := F.chart i
  let D := ball P.baseCenter P.baseRadius
  let f := fun z : ℂ => (z,t)
  obtain ⟨x,hx,he⟩ := h
  have ht : t ∈ ball (0:ℂ) P.fiberRadius := he ▸ hx.2.2
  have hmaps : MapsTo f D P.box := fun _ hz => ⟨hz,ht⟩
  have heq : F.plaque i t = (P.chart.symm ∘ f) '' D := by
    ext y
    constructor
    · rintro ⟨hy,e⟩
      refine ⟨(P.chart y).1,hy.2.1,?_⟩
      change P.chart.symm ((P.chart y).1,t) = y
      rw [← e]
      exact P.chart.left_inv hy.1
    · rintro ⟨z,hz,rfl⟩
      exact ⟨P.inverse_mem_domain (hmaps hz),congrArg Prod.snd
        (P.chart.right_inv (P.product_target (hmaps hz)))⟩
  rw [heq]
  have hd : IsPathConnected D := (convex_ball _ _).isPathConnected ⟨_,mem_ball_self P.base_pos⟩
  exact hd.image' (P.inverse_holomorphic.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hmaps)

theorem invariant {x y : X} (h : Relation.EqvGen F.samePlaque x y) :
    x ∈ C ↔ y ∈ C := by
  induction h with
  | rel x y r =>
    obtain ⟨i,t,⟨hx,ex⟩,hy,ey⟩ := r
    have eq : ((F.chart i).chart x).2 = ((F.chart i).chart y).2 := ex.trans ey.symm
    rw [← (F.chart i).zero_iff x hx,← (F.chart i).zero_iff y hy,eq]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem reaches (x : C) : IsLocallyConstant (fun y : C => y.val ∈ F.leaf x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨i,hi⟩ := mem_iUnion.mp (F.covers y.property)
  filter_upwards [continuous_subtypeVal.continuousAt ((F.chart i).domain_open.mem_nhds hi)]
    with z hz
  have h : Relation.EqvGen F.samePlaque y.val z.val :=
    .rel _ _ ⟨i,0,⟨hi,((F.chart i).zero_iff _ hi).mpr y.property⟩,
      hz,((F.chart i).zero_iff _ hz).mpr z.property⟩
  exact propext ⟨fun e => Relation.EqvGen.trans _ _ _ e (.symm _ _ h),
    fun e => Relation.EqvGen.trans _ _ _ e h⟩

theorem center_leaf (hc : _root_.IsConnected C) (x : X) (hx : x ∈ C) :
    F.leaf x = C := by
  let _ := isConnected_iff_connectedSpace.mp hc
  ext y
  refine ⟨fun h => (F.invariant h).mp hx,fun hy => ?_⟩
  have he := (F.reaches ⟨x,hx⟩).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  exact Eq.mp he (Relation.EqvGen.refl x)

end Boxes

end
end ANNS.ChapterIV.SmoothCurve
