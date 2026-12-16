module

public import Oka.UniformFinite

/-! Membership in the span of finitely many germs is local expressibility. For global generators it is measured by the germ of the cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {T : Type}

theorem expression (s : I → Sec M U) (hp : p ∈ U) (x : ComplexStalk.G c M p) :
    x ∈ familyAt c s hp ↔ ∃ (V : Opens Y) (i : V ≤ U) (hv : p ∈ V) (r : Row S I V),
      ComplexStalk.germ c M hv (lin s i r) = x := by
  let _ := structureAt c M p
  dsimp only [familyAt]
  rw [← Fintype.range_linearCombination,LinearMap.mem_range]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨V,i,hv,r,hr⟩ := Locality.represent_family z hp
    have h := (combine_germs c s i hv r).symm
    rw [show StalkRing.germ S hv ∘ r = z from funext hr] at h
    exact ⟨V,i,hv,r,h.trans hz⟩
  rintro ⟨V,i,hv,r,rfl⟩
  exact ⟨_,combine_germs c s i hv r⟩

theorem cokernel_zero (s : I → Sec M ⊤) (hp : p ∈ U) (x : Sec M U) :
    ComplexStalk.germ c _ hp (action (cokernel.π (Presentation.project s)) U x) = 0 ↔
      ComplexStalk.germ c M hp x ∈ familyAt c s (show p ∈ (⊤ : Opens Y) from trivial) := by
  rw [← ComplexStalk.morph_germ,expression]
  have h := ComplexStalk.exact c p (ShortComplex.exact_cokernel (Presentation.project s))
    (ComplexStalk.germ c M hp x)
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨z,hz⟩
    obtain ⟨W,i,hw,r,rfl⟩ := ComplexStalk.repr z hp
    exact ⟨W,le_top,hw,r,(ComplexStalk.morph_germ c (Presentation.project s) hw r).symm.trans hz⟩
  rintro ⟨V,i,hv,r,hr⟩
  exact ⟨ComplexStalk.germ c (Presentation.tuples S I) hv r,
    (ComplexStalk.morph_germ c (Presentation.project s) hv r).trans hr⟩
end Oka.Grauert.Uniformity
