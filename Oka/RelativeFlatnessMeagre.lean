module

public import Oka.RelativeFlatnessAbsolute

/-! Comparing relative and absolute orders detects the nonflat set outside a meagre set of parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem failure_meagre_at (H : IsStein X.A) (m : Coherent X.R M) (s : Fin r → Y.A.Global)
    (a : ∀ z : X, RegularAt f n z) (c : ∀ z : X, HasParameters (X.LocalRing z) (r+n))
    (h : k ≤ n) (u : ∀ᶠ z in 𝓝 x, orderAt (toPoint X) M k z) :
    MeagreAt (Y.A.tuple s ∘ f.base) (failure f M k) x := by
  generalize e : n-k = d
  induction d generalizing k M with
  | zero =>
    have l : k = n := by omega
    subst k
    have v := jump_meagre_at (q := 0) (x := x) f (nonfree_analytic m) s (by
      filter_upwards [u] with z b t
      rw [show r+0 = r+n-n by omega]
      exact order_dimension H m (c z) (by omega) b t)
    apply v.mono
    filter_upwards with z t
    have g : z ∈ nonfree M := by
      by_contra w
      exact t ((order_last m (a z)).mpr w)
    obtain ⟨l,w⟩ := localDim_finite X.atlas
      (show z ∈ nonfree M ∩ fibreSet f z from ⟨g,rfl⟩)
    exact ⟨g,by rw [w,Nat.cast_le]; exact Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨I,i,t,b⟩ := cover H m x
    have v := jump_meagre_at (q := n-k) (x := x) f (nonfree_analytic m) s (by
      filter_upwards [u] with z l w
      rw [show r+(n-k) = r+n-k by omega]
      exact order_dimension H m (c z) (by omega) l w)
    have j := ih (k := k+1) (relations_coherent m t) (by omega) (by
      filter_upwards [u,b] with z w o
      exact ((order_step m H (to_point (toPoint X) z (c z)) (by omega) t o).mp w).1)
      (by omega)
    apply (j.union v).mono
    filter_upwards [b] with z w y
    by_cases l : z ∈ onSet f (nonfree M) (n-k)
    · exact Or.inr l
    exact Or.inl fun p => y ((order_step m H (a z) h t w).mpr ⟨p,l⟩)

theorem stein_meagre (H : IsStein X.A) (m : Coherent X.R M) (s : Fin r → Y.A.Global)
    (a : ∀ z : X, RegularAt f n z) (c : ∀ z : X, HasParameters (X.LocalRing z) (r+n)) :
    IsMeagre (Y.A.tuple s '' badBase f M) := by
  rw [bad_image,image_image,← failure_zero]
  apply meagre_of_local
  intro x
  exact failure_meagre_at H m s a c (Nat.zero_le _) (Eventually.of_forall fun z =>
    (order_zero _ _ _).mpr (module_point _ _ _))
end Oka.Grauert.AnalyticSpace.RelativeFlatness
