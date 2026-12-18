module

public import Oka.CohomologyLinearMaps
public import Oka.LinearBoundary

/-! A short exact sequence whose quotient has no sections gives an isomorphism in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Cartan Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (c : ℂ →+* Coeff R ⊤)
variable (q : ℕ) {S : ShortComplex (SheafOfModules.{0} R)}


def removeQuotient (h : S.ShortExact) (hs : Subsingleton ((under S.X₃).H 0)) :
    let _ := complexModule c S.X₁ 0
    let _ := complexModule c S.X₂ 0
    (under S.X₁).H 0 ≃ₗ[ℂ] (under S.X₂).H 0 := by
  let _ := complexModule c S.X₁ 0
  let _ := complexModule c S.X₂ 0
  refine LinearEquiv.ofBijective (linearMap c 0 S.f) ⟨?_,?_⟩
  · have hm (z : Sec S.X₁ ⊤) :
        linearMap c 0 S.f (hzero S.X₁ z) = hzero S.X₂ (action S.f ⊤ z) :=
      Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X))
        ((SheafOfModules.toSheaf R).map S.f) z
    intro x y he
    obtain ⟨z,rfl⟩ := (hzero S.X₁).surjective x
    obtain ⟨w,rfl⟩ := (hzero S.X₁).surjective y
    rw [hm,hm] at he
    exact congrArg _ (Cech.inj h.mono_f _ ((hzero S.X₂).injective he))
  · intro x
    exact Sheaf.H.longSequence_exact₂ (under_exact h) x (hs.elim _ _)

end Oka.Grauert.Serre
