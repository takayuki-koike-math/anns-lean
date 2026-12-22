module

public import ANNSUedaBridge.HermanReserveSmall

/-! # ANNS III.3.11. The arithmetic step reduces to one estimate with a fixed tolerance. -/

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
variable {α β ε H : ℝ} {z : ℂ}

theorem WindowBound.quiet (a : WindowBound C α r H D) (c : 256 ≤ C)
    (h : Irrational α) (p : 0 < α) (l : α < 1) (e : 0 < ε)
    (q : payment * Real.exp (128-C) ≤ ε) (f : Wide V F α (padded α r)) :
    Quiet V F α ε H := by
  have z : 0 < H := by linarith [a.height]
  have u : α*H+10 ≤ padded α r := by linarith [a.buffer c]
  refine ⟨h,p,l,a.height,e,⟨by positivity,fun _ i => f.hol _ (band_mono u i),
    f.inj.mono (band_mono u),f.real,f.number⟩,?_⟩
  intro w hw
  apply le_trans _ (a.pay c q f.pos)
  apply f.near (a.buffer c)
  rwa [sub_sub_cancel]

theorem one_window (e : 0 < ε) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ α : ℝ, Irrational α → 0 < α → α < 1 →
      ∀ (V : CircleDeg1Liftˣ) (r : ℝ), 4*C ≤ r → Ready padded α r V →
        ∃ (s : ℝ) (F : ℂ → ℂ), 1 ≤ s ∧ Growth C (Real.log α⁻¹) r s ∧
          Quiet V F α ε (padded (Int.fract α⁻¹) s+100) := by
  obtain ⟨C,c,b⟩ := cost_for e
  refine ⟨C,c,?_⟩
  rintro α h p l W r u ⟨_,F,f⟩
  obtain ⟨s,_,k,g,a⟩ := reserved_windows h p l c u
  exact ⟨s,F,k,g,a.quiet c h p l e b f⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
