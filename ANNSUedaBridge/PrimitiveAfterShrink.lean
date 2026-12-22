module

public import ANNSUedaBridge.UnionRefinement

/-! # ANNS IV.1.41. An analytic correction on a whole smaller neighborhood. -/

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
open scoped Panels Functions
variable {D E : Panels C}

variable {J : Type} {Ω : Set X} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)

/-- If the correction equations hold on the selected open sets, then
the derived class vanishes on every subset of their union. -/
theorem zero_along {u : D.cycles} (h : u ∈ S.exactSolutions) (Y : Set X)
    (hy : Y ⊆ D.whole) (hw : Y ⊆ (iSup S.window : Opens X)) :
    (D.along Y hy).toGerm (onSet u Y hy) = 0 := by
  obtain ⟨g,hg⟩ := h
  let W (a : S.val) : Opens Y :=
    ⟨Subtype.val ⁻¹' S.window a,(S.window a).isOpen.preimage continuous_subtypeVal⟩
  have hall : iSup W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (hw x.property)
    exact (le_iSup W a) ha
  let r : Refinement (X := TopCat.of Y) (D.along Y hy).trace W :=
    ⟨S.idx,fun a _ ha => S.le a ha⟩
  let c := (D.along Y hy).analytic (onSet u Y hy)
  change c.cohomology = 0
  rw [← c.over_class hall r,Cycle.zero_iff_glues]
  let b (a : S.val) : (convergent Y).group (W a) :=
    ⟨fun x => stalk (g a) x.val.val x.property,fun p =>
      ⟨S.window a,(S.window a).isOpen,p.property,lift (g a).val,regular _,fun _ _ => rfl⟩⟩
  refine ⟨b,fun a d p ha hd => ?_⟩
  symm
  refine stalk_relation (f := u.val (S.idx a) (S.idx d)) (g := g d) (k := g a)
    (x := p.val) (hf := ⟨S.le a ha,S.le d hd⟩) (hg := hd) (hk := ha) ?_
  intro x _ hx hy
  have he := hg a d x hy hx
  rw [S.residual_at u g a d x hy hx] at he
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)).symm

theorem zero_refinement {u : D.cycles} (h : u ∈ S.exactSolutions)
    (r : Refines E D) (hs : E.whole ≤ iSup S.window) :
    ∃ b,E.boundary b = r.pull u := by
  rw [← E.onWhole_zero,r.pull_whole]
  exact S.zero_along h E.whole r.union_le hs

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
