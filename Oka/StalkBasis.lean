module

public import Oka.StalkIndependenceOpen

/-! Local frames lifting any prescribed basis at the central stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


abbrev synthesized (v : I → G c M p) :
    let _ := structureAt c M p
    (I → stalk S p) →ₗ[stalk S p] G c M p :=
  let _ := structureAt c M p
  Fintype.linearCombination (stalk S p) v

theorem onto_iff (v : I → G c M p) :
    Function.Surjective (synthesized c M p v) ↔ generates c M p v := by
  let _ := structureAt c M p
  rw [← LinearMap.range_eq_top]
  change (Fintype.linearCombination (stalk S p) v).range = ⊤ ↔ _
  rw [Fintype.range_linearCombination]

theorem sections (v : I → G c M p) (hM : M.IsFiniteType) (hg : generates c M p v) :
    ∃ (U : Opens Y) (hp : p ∈ U) (s : I → Sec M U),
      Generates M s ∧ germs c s hp = v := by
  obtain ⟨U,_,hu,s,rfl⟩ := representatives c v (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,h⟩ := near_generates c hM hu hg
  exact ⟨V,hv,_,h,funext fun j => at_res c i hv (s j)⟩

theorem lift_basis (v : I → G c M p) (hM : Coherent S M)
    (hv : Function.Bijective (synthesized c M p v)) :
    ∃ (U : Opens Y) (hp : p ∈ U) (s : I → Sec M U),
      Frame s ∧ germs c s hp = v := by
  obtain ⟨V,hp,s,hs,rfl⟩ := sections c M p v hM.1 ((onto_iff c M p v).mp hv.surjective)
  obtain ⟨W,j,hw,h⟩ := independent_near c hM hs hp hv.injective
  exact ⟨W,hw,_,h,funext fun k => at_res c j hw (s k)⟩

theorem frame_basis {s : I → Sec M U} (hs : Frame s) (hp : p ∈ U) :
    Function.Bijective (synthesized c M p (germs c s hp)) :=
  ⟨frame_injective c hs hp,(onto_iff c M p _).mpr (germs_generate c hs.1 hp)⟩

theorem near_of_basis (v : I → G c M p) (hM : Coherent S M)
    (hv : Function.Bijective (synthesized c M p v)) :
    FreeNear M p (Fintype.card I) := by
  obtain ⟨U,hu,s,hs,_⟩ := lift_basis c M p v hM hv
  exact ⟨U,hu,I,inferInstance,rfl,⟨trivialization s hs⟩⟩

theorem FreeNear.eventually {r : ℕ} (h : FreeNear M p r) :
    ∀ᶠ y in 𝓝 p, FreeNear M y r := by
  obtain ⟨U,hp,I,fI,hI,he⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hp) fun y hy => ⟨U,hy,I,fI,hI,he⟩

end Oka.Grauert.LocalRank
