module

public import Oka.AbOverMap

/-! Naturality of connecting maps across distinct base spaces; no exactness of pushforward needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AbOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CohomologyPull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}

variable {C : ShortComplex (AbSheaf Y)} {D : ShortComplex (AbSheaf X)}
variable (a : C ⟶ D.map (directAb i))

def row : C.map (inverseImage i) ⟶ D :=
  ShortComplex.homMk (adjoint i a.τ₁) (adjoint i a.τ₂) (adjoint i a.τ₃)
    (adjoint_natural i a.τ₁ C.f D.f a.τ₂ a.comm₁₂.symm).symm
    (adjoint_natural i a.τ₂ C.g D.g a.τ₃ a.comm₂₃.symm).symm

theorem delta (e : C.ShortExact) (e' : D.ShortExact) (q : ℕ) (x : C.X₃.H q) :
    map i a.τ₁ (q+1) (Sheaf.H.δ e q (q+1) rfl x) =
      Sheaf.H.δ e' q (q+1) rfl (map i a.τ₃ q x) := by
  change Sheaf.H.map (adjoint i a.τ₁) (q+1)
    (CohomologyPull.pull i C.X₁ (q+1) (Sheaf.H.δ e q (q+1) rfl x)) = _
  rw [CohomologyPull.delta]
  exact (Sheaf.H.δ_naturality _ _ rfl (CohomologyPull.exact i e) e' (row i a)
    (CohomologyPull.pull i C.X₃ q x)).symm
end Oka.Grauert.AbOver
