module

public import ANNSUedaBridge.GermEquation

/-! # ANNS IV.2.27. Passing from germ equations to exact equations on a countable refinement. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable {D : Panels C} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)

theorem refine_inside (hc : IsCompact C) (W : S.val → Opens X)
    (hw : ∀ x ∈ C,∃ a : S.val,x ∈ W a) (hsub : ∀ a,W a ≤ S.window a) :
    ∃ t : D.Selection A,∃ k : t.val → S.val,
      (∀ a,t.idx a = S.idx (k a)) ∧ ∀ a,t.window a ≤ W (k a) := by
  classical
  let P (a : D.Key) := ∃ d : S.val,a.1 = S.idx d ∧ D.basic a ≤ W d
  have he (x : X) (hx : x ∈ C) : ∃ a : D.Key,x ∈ D.basic a ∧ P a := by
    obtain ⟨d,hd⟩ := hw x hx
    obtain ⟨v,hm,hv⟩ := D.basic_inside (W d).isOpen hd (S.le d (hsub d hd))
    exact ⟨⟨S.idx d,v⟩,hm,d,rfl,hv⟩
  obtain ⟨s,hs,hc'⟩ := D.finite_subfamily hc P he
  have ha (a) (h : a ∈ s) : ∃ j,(D.basic a : Set X) ⊆ A.domain j := by
    obtain ⟨d,_,hd⟩ := hs a h
    exact ⟨S.chart d,fun _ hy => S.subset d (hsub d (hd hy))⟩
  let t : D.Selection A := ⟨s,ha,hc'⟩
  exact ⟨t,fun a => (hs a.val a.property).choose,fun a => (hs a.val a.property).choose_spec.1,
    fun a => (hs a.val a.property).choose_spec.2⟩

theorem shrink_residual [T2Space X] (hc : IsCompact C) (u : D.cycles) (b : S.Vertices)
    (h : ∀ a d x,x ∈ C → x ∈ S.window a → x ∈ S.window d →
      ∀ᶠ y in 𝓝 x,S.residual u b a d y = 0) :
    ∃ t : D.Selection A,u ∈ t.exactSolutions := by
  obtain ⟨W,hw,hs,he⟩ := shrink_pairs hc S.window S.property.2
    (fun a d x => S.residual u b a d x = 0) h
  obtain ⟨t,k,hk,hW⟩ := S.refine_inside hc W hw hs
  let sub (a : t.val) := (hW a).trans (hs (k a))
  let b' : t.Vertices := fun a => restrictMap (sub a) (b (k a))
  refine ⟨t,b',fun a d x ha hd => ?_⟩
  have hq := he (k a) (k d) x (hW a ha) (hW d hd)
  rw [residual_at _ _ _ _ _ x (sub a ha) (sub d hd)] at hq
  rw [residual_at _ _ _ _ _ x ha hd]
  have g : ∀ (i j : Fin D.size) (hi : x ∈ D.patch i) (hj : x ∈ D.patch j),
      i = S.idx (k a) → j = S.idx (k d) →
      ev x ha (b' a) - D.atPoint i j x hi hj u.val - ev x hd (b' d) = 0 := by
    rintro i j hi hj rfl rfl
    exact hq
  exact g _ _ _ _ (hk a) (hk d)

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
