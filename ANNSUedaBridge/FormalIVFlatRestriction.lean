module

public import ANNSUedaBridge.FormalIVRestriction
public import ANNSUedaBridge.FormalIVFlatTest
public import Oka.FormalComparisonRees

/-! # ANNS IV.2.14. Flatness of restriction for the complete rings -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

namespace Layers.Hom
variable {A C : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, CommRing (C n)]
variable {D : Layers A} {E : Layers C} (g : D.Hom E)

/-- The finite quotients need only be flat over the corresponding finite quotients
of the source.  The two ideals of definition are allowed to be different. -/
theorem flat_of_finite [IsNoetherianRing (A 0)] [IsNoetherianRing (C 0)]
    (fd : (D.b 1).FG) (fe : (E.b 1).FG) (flat : ∀ j, (g.atLevel j).Flat) :
    g.map.Flat := by
  have := D.noetherian fd
  have := E.noetherian fe
  have := E.complete fe
  apply flat_of_approx g.map E.ideal
  intro l a x he n
  obtain ⟨k,hk⟩ := Oka.Grauert.FormalComparison.correction D.ideal (row a)
  let m := k+n
  refine approximate (D.ev m) (E.ev m) (g.atLevel m) (D.ev_surjective m)
    (E.ev_surjective m) (fun _ => rfl) (flat m) he (E.ideal ^ n) ?_ ?_
  · rw [E.kernel fe]
    exact Ideal.pow_le_pow_right (show n ≤ m+1 by unfold m; omega)
  · intro z hz
    rw [D.kernel fd] at hz
    have h : row a z ∈ D.ideal ^ (k+n) • (⊤ : Submodule D.B D.B) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_succ m) hz
    obtain ⟨w,hw,herr⟩ := hk k le_rfl n z h
    refine ⟨w,hw,fun i => g.map_power n ?_⟩
    exact (vector_mem _ _).mp herr i

theorem flat [IsNoetherianRing (A 0)] [IsNoetherianRing (A 1)]
    [IsNoetherianRing (C 0)] [IsNoetherianRing (C 1)]
    (h : ∀ j, (g.atLevel j).Flat) : g.map.Flat :=
  g.flat_of_finite (IsNoetherian.noetherian _) (IsNoetherian.noetherian _) h

end Layers.Hom

end ANNS.ChapterIV.SteinLimit
