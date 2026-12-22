module

public import ANNSUedaBridge.RossiRefinement
public import ANNSUedaBridge.PanelKernel
public import ANNSUedaBridge.PanelUnion

/-! # ANNS IV.6.15. Completing the jet windows by the complement of the exceptional set -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}
namespace PatchExtension
variable (S : D.Selection A) (h : IsClosed C) (w : W ≤ D.whole)

abbrev Ind := S.val ⊕ Fin D.size

/-- The second family does not meet the support of the jets. -/
def patch (W : Opens X) : Ind S → Opens W
  | .inl i => ⟨Subtype.val ⁻¹' S.window i,(S.window i).isOpen.preimage continuous_subtypeVal⟩
  | .inr j => ⟨Subtype.val ⁻¹' ((D.patch j : Set X) ∩ Cᶜ),
    ((D.patch j).isOpen.inter h.isOpen_compl).preimage continuous_subtypeVal⟩

def expand : Patches D W (Ind S) where
  B := patch S h W
  total := by
    refine top_unique fun y _ => Opens.mem_iSup.mpr ?_
    by_cases k : y.val ∈ C
    · obtain ⟨i,hi⟩ := S.property.2 y.val k
      exact ⟨.inl i,hi⟩
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show y.val ∈ iSup D.patch from w y.property)
    exact ⟨.inr j,hj,k⟩
  idx := Sum.elim S.idx id
  le := by
    rintro (i|j) y hy
    · exact S.le i hy
    · exact hy.1

variable (e : SurfaceMatch L) (b : S.Vertices)

/-- Our panel residual is bᵢ − uᵢⱼ − bⱼ, while the Čech coboundary
is vⱼ − vᵢ. We therefore use vᵢ = −bᵢ on the selected windows. -/
def tentative : ∀ i, Sec L ((expand S h w).B i)
  | .inl i => -onOpen (V:=(expand S h w).B (.inl i)) e (fun _ hx => hx) (b i)
  | .inr _ => 0

theorem tentative_pt (i : S.val) (p : (expand S h w).B (.inl i)) :
    pt L p (tentative S h w e b (.inl i)) = -ev (U:=S.window i) p.val.val p.property (b i) := by
  unfold tentative
  rw [map_neg,pt_onOpen]

end PatchExtension
end RossiTest
end
end ANNS.ChapterIV.JetTopology
