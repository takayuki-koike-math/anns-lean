module

public import ANNSUedaBridge.GermSolutions

/-! # ANNS IV.2.27. Pointwise cocycle identities and equations of analytic germs. -/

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

variable (u : D.cycles) (b : S.Vertices) (a d : S.val)

theorem germ_equation_iff (p : C) (ha : p.val ∈ S.window a) (hd : p.val ∈ S.window d) :
    stalk (b a) p.val ha =
      (D.analytic u).val (S.idx a) (S.idx d) p (S.le a ha) (S.le d hd) + stalk (b d) p.val hd ↔
      ∀ᶠ x in 𝓝 p.val,S.residual u b a d x = 0 := by
  let y := (D.analytic u).val (S.idx a) (S.idx d) p (S.le a ha) (S.le d hd)
  constructor
  · intro he
    have t : stalk (b a) p.val ha - y - stalk (b d) p.val hd = 0 :=
      sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr he)
    have h : ∀ᶠ x in 𝓝ˢ ({p.val} : Set X), S.residual u b a d x = 0 :=
      Filter.Germ.coe_eq.mp (congrArg Subtype.val t)
    rwa [nhdsSet_singleton] at h
  intro h
  apply sub_eq_iff_eq_add'.mp
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  exact h

theorem germ_zero {v : D.cycles} (h : v ∈ S.exactSolutions) : D.toGerm v = 0 := by
  obtain ⟨g,hg⟩ := h
  change (D.analytic v).cohomology = 0
  rw [← (D.analytic v).over_class S.covers S.refines,Cycle.zero_iff_glues]
  let t (i : S.val) : (convergent C).group (S.tr i) :=
    ⟨fun x => stalk (g i) x.val.val x.property,fun p =>
      ⟨S.window i,(S.window i).isOpen,p.property,lift (g i).val,regular _,fun _ _ => rfl⟩⟩
  refine ⟨t,fun i j p hi hj => (S.germ_equation_iff v g i j p hi hj).mpr ?_⟩
  filter_upwards [(S.window i).isOpen.mem_nhds hi,(S.window j).isOpen.mem_nhds hj] with x h1 h2
  exact hg i j x h1 h2

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
