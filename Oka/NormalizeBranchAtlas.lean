module

public import Oka.NormalizeBranchPresentation
public import Oka.NormalizeAtlas

/-! An analytic atlas on the space of branches over any reduced complex space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

variable [T2Space X] [LocallyCompactSpace X]

theorem embedded_at (a : Atlas A) (w : Branch A) :
    EmbeddedAt (functions A) w := by
  obtain ⟨U,hp,n,Z,u,v,I,i,G,h,t⟩ := data_near a w.base
  exact ⟨pre (projection A) U,hp,_,_,presentation_linear (presentation a h t)
    (Module.finBasis ℂ ((Fin n → ℂ) × (I → ℂ))).equivFun.toContinuousLinearEquiv⟩

/-- The space of branches, with the functions induced by weak germs, is
a reduced complex space, with no dimension bound on the original space. -/
theorem atlas (a : Atlas A) : Atlas (functions A) :=
  atlas_iff.mpr (embedded_at a)

theorem branch_model (a : Atlas A) (w : Branch A) :
    ∃ (n : ℕ) (Z : Set (Fin n → ℂ)) (u : Branch A → (Fin n → ℂ))
      (v : (Fin n → ℂ) → Branch A), Model (functions A) Z u v w :=
  exists_model (atlas a) w
end Oka.Grauert.Normalize
