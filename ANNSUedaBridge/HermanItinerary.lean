module

public import ANNSUedaBridge.HermanIrrational

/-! # ANNS III.3.11. Constructing a rotation number with prescribed continued-fraction entries. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

structure Entries (θ : ℝ) (a : ℕ → ℕ) : Prop where
  irr : Irrational θ
  unit : θ ∈ Ioo (0:ℝ) 1
  pos : ∀ i, 1 ≤ a i
  eq : ∀ i, (alpha θ i)⁻¹ = (a i:ℝ) + alpha θ (i+1)

theorem realize (p : ∀ i, 1 ≤ a i) : ∃ θ, Entries θ a := by
  obtain ⟨u,v,e⟩ := infinite_windows p
  have t := entry_eq p v e
  have s (i : ℕ) : alpha (u 0) i = u i := by
    induction i with
    | zero => exact Int.fract_eq_self.mpr ⟨(t 0).1.le,(t 0).2.1⟩
    | succ i ih =>
      rw [alpha_succ,ih,(t i).2.2,Int.fract_natCast_add,
        Int.fract_eq_self.mpr ⟨(t _).1.le,(t _).2.1⟩]
  refine ⟨u 0,irr_of_positive (fun i => by rw [s]; exact (t i).1),
    ⟨(t 0).1,(t 0).2.1⟩,p,?_⟩
  intro i
  rw [s,s,(t i).2.2]

theorem Entries.lower (e : Entries θ a) (i : ℕ) : (a i:ℝ) < (alpha θ i)⁻¹ := by
  rw [e.eq]
  exact lt_add_of_pos_right _ (alpha_pos e.irr _)

theorem Entries.upper (e : Entries θ a) (i : ℕ) : (alpha θ i)⁻¹ < (a i:ℝ)+1 := by
  rw [e.eq]
  linarith [alpha_lt θ (i+1)]

theorem Entries.log_lower (e : Entries θ a) (i : ℕ) :
    Real.log (a i) < cost θ i :=
  Real.log_lt_log (by exact_mod_cast (show 0 < a i from e.pos i) : 0 < (a i:ℝ)) (e.lower _)

theorem Entries.log_upper (e : Entries θ a) (i : ℕ) :
    cost θ i < Real.log ((a i:ℝ)+1) :=
  Real.log_lt_log (inv_pos.mpr (alpha_pos e.irr i)) (e.upper _)

end Herman
end
end ANNS.ChapterIII.Dynamics
