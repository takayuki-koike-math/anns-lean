module

public import Oka.SyzygyNaturality

/-! An explicit iterated connecting isomorphism, natural in the module and compatible with scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)


def iterated : ∀ (j n k : ℕ), n+1+j = k →
    ((under (syz I j)).H (n+1) ≃+ (under M).H k)
  | 0,n,k,h => by
    subst k
    exact AddEquiv.refl _
  | j+1,n,k,h =>
    (AddEquiv.ofBijective (Serre.δ I j (n+1)) ⟨delta_inj I j n,delta_onto I j _⟩).trans
      (iterated j (n+1) k (by omega))

theorem iterated_natural (j n k : ℕ) (h : n+1+j = k) (x : (under (syz I j)).H (n+1)) :
    iterated J j n k h (Sheaf.H.map (mapAb (syzMap a I J j)) (n+1) x) =
      Sheaf.H.map (mapAb a) k (iterated I j n k h x) := by
  induction j generalizing n with
  | zero => subst k; rfl
  | succ j ih =>
    have h' : n+1+1+j = k := by omega
    change iterated J j (n+1) k h' (Serre.δ J j (n+1)
      (Sheaf.H.map (mapAb (syzMap a I J (j+1))) (n+1) x)) = _
    rw [delta_natural,ih]
    rfl

theorem iterated_smul (j n k : ℕ) (h : n+1+j = k) (s : Coeff R ⊤)
    (x : (under (syz I j)).H (n+1)) :
    iterated I j n k h (Sheaf.H.map (Serre.mult _ s) (n+1) x) =
      Sheaf.H.map (Serre.mult _ s) k (iterated I j n k h x) := by
  induction j generalizing n with
  | zero => subst k; rfl
  | succ j ih =>
    have h' : n+1+1+j = k := by omega
    change iterated I j (n+1) k h' (Serre.δ I j (n+1)
      (Sheaf.H.map (Serre.mult _ s) (n+1) x)) = _
    exact (congrArg (iterated I j (n+1) k h')
      (delta_smul s (row_exact I j) (n+1) x)).trans (ih (n+1) h' _)

end Oka.Grauert.Canonical
