module

public import ANNSUedaBridge.HermanCycleIterate

/-! # ANNS III.3.11. Preserving individual periodic orbits in a locally uniform limit. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
variable {Uₙ : ℕ → CircleDeg1Liftˣ}

theorem InteriorLimit.loop (b : InteriorLimit f F R) (l : r < R) (s : r ≤ 2)
    (j : ∀ n, BandLift (Uₙ n) (f n) R)
    (u : ∀ᶠ n in atTop, Loop (f n) p q r) : Loop F p q r := by
  have a (n) : ∃ z ∈ closedBall (0:ℂ) 3, Loop (f n) p q r →
      (∀ i ≤ q, (f n)^[i] z ∈ band r) ∧ (f n)^[q] z = z+p := by
    by_cases t : Loop (f n) p q r
    · obtain ⟨z,o,e⟩ := t.bounded_base (j n) l.le s
      exact ⟨z,o,fun _ => e⟩
    exact ⟨0,mem_closedBall_self (by norm_num),fun h => (t h).elim⟩
  choose z m d using a
  obtain ⟨w,_,φ,k,e⟩ := (isCompact_closedBall (0:ℂ) 3).tendsto_subseq m
  have x := (k.tendsto_atTop.eventually u).mono fun i h => d _ h
  have c := (b.sub k.tendsto_atTop).iterate l (uₙ:=z ∘ φ) (x.mono fun _ h => h.1) e
  refine ⟨u.exists.choose_spec.1,w,fun i hi => (c i hi).2,?_⟩
  exact tendsto_nhds_unique (c q le_rfl).1
    ((e.add_const (p:ℂ)).congr' (x.mono fun _ h => h.2.symm))
end Herman
end
end ANNS.ChapterIII.Dynamics
