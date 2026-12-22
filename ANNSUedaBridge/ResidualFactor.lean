module

public import ANNSUedaBridge.ResidualJet

/-! # ANNS IV.2.27. A jet correction is exactly an ambient equation with holomorphic quotient. -/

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

theorem matches_of_factor (c : space (S.window a ⊓ S.window d))
    (hc : ∀ x (ha : x ∈ S.window a) (hd : x ∈ S.window d),
      S.residual u b a d x = A.coord (S.chart a) x ^ (n+1) *
        ev (U := S.window a ⊓ S.window d) x ⟨ha,hd⟩ c) :
    S.Matches u b a d n := by
  apply (S.matches_iff u b a d n).mpr
  intro x hp hx
  let w := germ A (S.chart a) x (S.subset a hx.1)
  have hw : w ∈ ideal C x := by
    have hgen : Ideal.span {w} = ideal C x := A.generates (S.chart a) x ⟨hp,S.subset a hx.1⟩
    rw [← hgen]
    exact Ideal.subset_span (mem_singleton w)
  have he : Main.scalarPointGerm _ (S.window a ⊓ S.window d : Opens X).isOpen
      (S.residual u b a d) (S.residual_hol u b a d) x hx = w^(n+1) * stalk c x hx := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [(S.window a ⊓ S.window d : Opens X).isOpen.mem_nhds hx] with y hy
    exact (hc y hy.1 hy.2).trans (congrArg (A.coord (S.chart a) y ^ (n+1) * ·) (value c hy).symm)
  rw [he]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw _)

theorem factor_of_matches (h : interior C = ∅) (hm : S.Matches u b a d n) :
    ∃ c : space (S.window a ⊓ S.window d),
      ∀ x (ha : x ∈ S.window a) (hd : x ∈ S.window d),
      S.residual u b a d x = A.coord (S.chart a) x ^ (n+1) *
        ev (U := S.window a ⊓ S.window d) x ⟨ha,hd⟩ c := by
  obtain ⟨c,hc⟩ := Division.global_division (U := S.window a ⊓ S.window d)
    A (S.chart a) (fun _ hx => S.subset a hx.1) h _ (S.residual_hol u b a d)
    ((S.matches_iff u b a d n).mp hm)
  exact ⟨c,fun x ha hd => hc x ⟨ha,hd⟩⟩

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
