module

public import ANNSUedaBridge.GermVertices

/-! # ANNS IV.2.27. Exact corrections on a fixed finite family form a linear relation. -/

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

def exactSolutions (S : D.Selection A) : Set D.cycles :=
  {u | ∃ b : S.Vertices,∀ a d x,x ∈ S.window a → x ∈ S.window d →
    S.residual u b a d x = 0}

abbrev Pairs := D.cycles × S.Vertices

def equationPair (t : S.Tests) : S.Pairs →L[ℂ] ℂ :=
  (S.equation 0 t).comp ({
    toFun v := (v.1,v.2,0)
    map_add' _ _ := Prod.ext rfl (Prod.ext rfl (zero_add (0 : S.Factors)).symm)
    map_smul' z _ := Prod.ext rfl (Prod.ext rfl (show (0 : S.Factors) = z • (0 : S.Factors) from (smul_zero z).symm))
    cont := continuous_fst.prodMk (continuous_snd.prodMk continuous_const) } : S.Pairs →L[ℂ] S.Triples)

theorem evaluated (u : D.cycles) (b : S.Vertices) (a d : S.val) (x : X)
    (ha : x ∈ S.window a) (hd : x ∈ S.window d) :
    S.equationPair ⟨a,d,x,ha,hd⟩ (u,b) = S.residual u b a d x := by
  rw [S.residual_at u b a d x ha hd]
  change (ev x ha (b a) - D.atPoint (S.idx a) (S.idx d) x (S.le a ha) (S.le d hd) u.val - ev x hd (b d)) - A.coord (S.chart a) x ^ (0+1) *
    ev (U := S.window a ⊓ S.window d) x ⟨ha,hd⟩ 0 = _
  rw [map_zero,mul_zero,sub_zero]

theorem present_exact [T2Space X] : Presented D.cycles S.exactSolutions := by
  let q : S.Pairs →L[ℂ] D.cycles := ContinuousLinearMap.fst ℂ _ _
  have e : S.exactSolutions = {u | ∃ v : S.Pairs,q v = u ∧ ∀ i,S.equationPair i v = 0} := by
    ext u
    constructor
    · rintro ⟨b,h⟩
      refine ⟨⟨u,b⟩,rfl,?_⟩
      rintro ⟨a,d,x,ha,hd⟩
      exact (S.evaluated u b a d x ha hd).trans (h a d x ha hd)
    rintro ⟨⟨v,b⟩,rfl,h⟩
    exact ⟨b,fun a d x ha hd => (S.evaluated v b a d x ha hd).symm.trans (h ⟨a,d,x,ha,hd⟩)⟩
  rw [e]
  exact Presented.equations (E := ↥D.cycles) (G := S.Pairs) (ι := S.Tests) q S.equationPair

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
