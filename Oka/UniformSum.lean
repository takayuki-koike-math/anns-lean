module

public import Oka.UniformSubsheaf

/-! The stalk of a supremum of sheaf submodules is the sum of their images, with no finiteness or coherence assumption. -/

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

theorem stalk_mono {K L : M.Submodule} (e : K ≤ L) (x : X) :
    stalkImage c K x ≤ stalkImage c L x :=
  le_stalkImage c K (fun U => e (op U)) x

theorem le_iff {K L : M.Submodule} :
    K ≤ L ↔ ∀ x : X, stalkImage c K x ≤ stalkImage c L x := by
  refine ⟨fun h => stalk_mono c h,?_⟩
  intro h U s hs
  exact (germ_test c L (U := U.unop) s).mpr (fun x hx =>
    h x (into c K (U := U.unop) s hs hx))

theorem sum_stalk (K : T → M.Submodule) (x : X) :
    stalkImage c (⨆ t, K t) x = ⨆ t, stalkImage c (K t) x := by
  let P := fun y => ⨆ t, stalkImage c (K t) y
  have e : (⨆ t, K t) ≤ JetInterpolation.condition c P := by
    apply iSup_le
    intro t U s hs y hy
    exact (le_iSup (fun i => stalkImage c (K i) y) t)
      (into c (K t) (U := U.unop) s hs hy)
  refine le_antisymm ((stalk_mono c e x).trans ?_)
    (iSup_le fun t => stalk_mono c (le_iSup K t) x)
  rintro _ ⟨z,rfl⟩
  obtain ⟨V,i,hv,t,rfl⟩ := ComplexStalk.repr z (show x ∈ (⊤ : Opens X) from trivial)
  change ComplexStalk.morph _ _ _ _ ∈ _
  rw [ComplexStalk.morph_germ]
  exact JetInterpolation.mem c P t hv
end Oka.Grauert.Uniformity
