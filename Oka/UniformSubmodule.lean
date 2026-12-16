module

public import Oka.UniformCompact

/-! The germwise submodule cut out by a family of sections has exactly their span as its stalk image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

variable (s : T → Sec M ⊤)

abbrev generated := JetInterpolation.constrained c (spanOf c s)

abbrev embed : generated c s ⟶ M := JetInterpolation.inclusion c (spanOf c s)

def generator (t : T) : Sec (generated c s) ⊤ :=
  JetInterpolation.sectionOf c (spanOf c s) (s t) fun _ h => family_mem c s h t

theorem image_span {L : SheafOfModules.{0} R} (f : L ⟶ M) (r : T → Sec L U) (hp : p ∈ U) :
    let _ := structureAt c L p
    let _ := structureAt c M p
    (familyAt c r hp).map (FormalComparison.linear c p f) =
      familyAt c (fun t => action f U (r t)) hp := by
  let _ := structureAt c L p
  let _ := structureAt c M p
  have e : FormalComparison.linear c p f ∘ germs c r hp =
      germs c (fun t => action f U (r t)) hp :=
    funext fun t => ComplexStalk.morph_germ c f hp (r t)
  dsimp only [familyAt]
  rw [Submodule.map_span,← range_comp,e]

theorem stalk_range (p : X) :
    let _ := structureAt c (generated c s) p
    let _ := structureAt c M p
    LinearMap.range (FormalComparison.linear c p (embed c s)) = spanOf c s p := by
  let _ := structureAt c (generated c s) p
  let _ := structureAt c M p
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨U,i,hu,t,rfl⟩ := ComplexStalk.repr z (show p ∈ (⊤ : Opens X) from trivial)
    change ComplexStalk.morph _ _ _ _ ∈ _
    rw [ComplexStalk.morph_germ]
    exact JetInterpolation.mem c (spanOf c s) t hu
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨ComplexStalk.germ c (generated c s) trivial (generator c s j),
    ComplexStalk.morph_germ c (embed c s) trivial _⟩
end Oka.Grauert.Uniformity
