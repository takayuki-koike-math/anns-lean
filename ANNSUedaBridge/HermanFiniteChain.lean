module

public import ANNSUedaBridge.HermanFiniteIndex

/-! # ANNS III.3.11. Finite iteration up to the first available arithmetic target. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {d : ℝ → ℝ → ℝ}

theorem Allowance.advance (a : Allowance C A D) (h : Irrational θ)
    (b : B ≤ 2*D) (o : Ready d (alpha θ m) r V) (j : 4*D ≤ r)
    (s : ∀ i < k, SingleStep d B C (alpha θ (m+i))) :
    ∃ (W : CircleDeg1Liftˣ) (t : ℝ), Ready d (alpha θ (m+k)) t W ∧
      quota θ A D m k ≤ t ∧
      (RotationConjugate W (alpha θ (m+k)) ↔ RotationConjugate V (alpha θ m)) := by
  induction k with
  | zero => exact ⟨V,r,o,(a.start _ _).trans j,Iff.rfl⟩
  | succ k ih =>
    obtain ⟨U,t,p,q,v⟩ := ih fun i l => s i (Nat.lt_succ_of_lt l)
    have l : B ≤ t := by linarith only [a.reserve h m k,q,b,Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨W,y,c,w,x⟩ := (s k (Nat.lt_succ_self k) U t l p).next h
    refine ⟨W,y,?_,a.pass h q w,?_⟩
    · rwa [← Nat.add_assoc]
    rw [← Nat.add_assoc]
    exact c.trans v

theorem Allowance.finish (a : Allowance C A D) (h : Irrational θ) (z : IsBrjuno θ)
    (v : 664000 ≤ A) (b : B ≤ 2*D) (o : Ready d (alpha θ m) r V) (j : 4*D ≤ r)
    (u : phi (alpha θ (m+k)) ≤ height (alpha θ m) k)
    (s : ∀ i < k, SingleStep d B C (alpha θ (m+i))) :
    RotationConjugate V (alpha θ m) := by
  obtain ⟨W,_,f,l,c⟩ := a.advance h b o j s
  exact c.mp (f.conjugate (irrational h _) (brjuno_shift h z _) ((a.target h v u).trans l))

end Herman
end
end ANNS.ChapterIII.Dynamics
