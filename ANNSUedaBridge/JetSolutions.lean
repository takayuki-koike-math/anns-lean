module

public import ANNSUedaBridge.JetEquations

/-! # ANNS IV.2.27. A Fréchet parametrization of each projected solution set. -/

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

def solutions (n : ℕ) : Set D.cycles :=
  {u | ∃ b : S.Vertices,∃ c : S.Factors,∀ a d (x : X)
    (ha : x ∈ S.window a) (hd : x ∈ S.window d),
    ev x ha (b a) - D.atPoint (S.idx a) (S.idx d) x (S.le a ha) (S.le d hd) u.val -
       ev x hd (b d) =
      A.coord (S.chart a) x ^ (n+1) * ev (U := S.window a ⊓ S.window d) x ⟨ha,hd⟩ (c a d)}

theorem presented [T2Space X] (n : ℕ) : Presented D.cycles (S.solutions n) := by
  let q : S.Triples →L[ℂ] D.cycles := ContinuousLinearMap.fst ℂ _ _
  have e : S.solutions n = {u | ∃ v : S.Triples,q v = u ∧ ∀ i,S.equation n i v = 0} := by
    ext u
    constructor
    · rintro ⟨b,c,h⟩
      refine ⟨⟨u,b,c⟩,rfl,?_⟩
      rintro ⟨a,d,x,ha,hd⟩
      exact sub_eq_zero.mpr (h a d x ha hd)
    rintro ⟨⟨v,b,c⟩,rfl,h⟩
    exact ⟨b,c,fun a d x ha hd => sub_eq_zero.mp (h ⟨a,d,x,ha,hd⟩)⟩
  rw [e]
  exact Presented.equations (E := ↥D.cycles) (G := S.Triples) (ι := S.Tests) q (S.equation n)

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
