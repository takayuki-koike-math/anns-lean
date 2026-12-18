module

public import Oka.TraceOverRow

/-! Forgetting coefficients on a ringed-space arrow intertwines the cohomology sequences of the traces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {i : TopCat.of X ⟶ TopCat.of Y} (σ : Ringed.Arrow R S i)
variable {M M₁ : SheafOfModules.{0} S} {N N₁ : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {Z : Set X} {W : Set Y} (t : Set.MapsTo i Z W)

abbrev forget : under M ⟶ (directAb i).obj (under N) :=
  (SheafOfModules.toSheaf S).map v

theorem forget_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push σ N₁)
    (e : a ≫ w = v ≫ (direct σ).map b) :
    (SheafOfModules.toSheaf S).map a ≫ forget σ w =
      forget σ v ≫ (directAb i).map ((SheafOfModules.toSheaf R).map b) :=
  ((SheafOfModules.toSheaf S).map_comp a w).symm.trans
    ((congrArg (SheafOfModules.toSheaf S).map e).trans
      ((SheafOfModules.toSheaf S).map_comp v _))

variable {C : ShortComplex (SheafOfModules.{0} S)}
variable {D : ShortComplex (SheafOfModules.{0} R)}
variable (a : C ⟶ D.map (direct σ))

def forgetRow : C.map (SheafOfModules.toSheaf S) ⟶
    (D.map (SheafOfModules.toSheaf R)).map (directAb i) :=
  ShortComplex.homMk (forget σ a.τ₁) (forget σ a.τ₂) (forget σ a.τ₃)
    (forget_natural σ a.τ₁ C.f D.f a.τ₂ a.comm₁₂.symm).symm
    (forget_natural σ a.τ₂ C.g D.g a.τ₃ a.comm₂₃.symm).symm

theorem module_delta (e : C.ShortExact) (e' : D.ShortExact) (q : ℕ)
    (x : (CompactTrace.inv W (under C.X₃)).H q) :
    map i (forget σ a.τ₁) t (q+1) (Sheaf.H.δ (CompactTrace.module_exact e W) q (q+1) rfl x) =
      Sheaf.H.δ (CompactTrace.module_exact e' Z) q (q+1) rfl (map i (forget σ a.τ₃) t q x) :=
  delta i t (forgetRow σ a) (under_exact e) (under_exact e') q x
end Oka.Grauert.TraceOver
