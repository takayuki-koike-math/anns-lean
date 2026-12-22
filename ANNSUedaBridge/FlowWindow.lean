module

public import ANNSUedaBridge.ConvexSuspension

/-! # ANNS V.3.6. Admissible finite iterates and passage through the window. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}

def orbit (n : ℕ) (w : ℂ) := (S.f : ℂ → ℂ)^[n] w

theorem orbit_succ (n : ℕ) (w : ℂ) : S.orbit (n+1) w = S.f (S.orbit n w) :=
  iterate_succ_apply' _ _ _

def Admits (n : ℕ) (w : ℂ) := ∀ m ≤ n, S.orbit m w ∈ S.f.source

def Pass (U : Set S.Surface) (n : ℕ) (z w : ℂ) :=
  S.Admits n w ∧ S.point (z,S.orbit n w) ∈ U

variable {S}

theorem Admits.mono (h : S.Admits n w) (he : m ≤ n) : S.Admits m w :=
  fun k hk => h k (hk.trans he)

theorem Admits.next (h : S.Admits n w) (he : S.f (S.orbit n w) ∈ S.f.source) :
    S.Admits (n+1) w := by
  intro m hm
  rcases hm.eq_or_lt with rfl|h'
  · rwa [orbit_succ]
  exact h m (Nat.le_of_lt_succ h')

theorem Admits.analytic (h : S.Admits n w) : AnalyticAt ℂ (S.orbit n) w := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    have k := h.mono (Nat.le_succ _)
    rw [show S.orbit (n+1) = S.f ∘ S.orbit n from funext (S.orbit_succ n)]
    exact (S.germ.regular _ (k n le_rfl)).comp (ih k)

theorem Admits.near (h : S.Admits n w) : ∀ᶠ t in 𝓝 w, S.Admits n t := by
  induction n with
  | zero =>
    filter_upwards [S.f.open_source.mem_nhds (h 0 le_rfl)] with t ht m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact ht
  | succ n ih =>
    have k := h.mono (Nat.le_succ _)
    filter_upwards [ih k,h.analytic.continuousAt.eventually
      (S.f.open_source.mem_nhds (h (n+1) le_rfl))] with t ht hu
    exact ht.next (by rwa [← S.orbit_succ])

theorem Pass.near (h : S.Pass U n z w) (ho : IsOpen U) (hz : z ∈ S.strip) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,w), S.Pass U n p.1 p.2 := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => S.point (p.1,S.orbit n p.2)) (z,w) :=
    (S.point_hol (p := (z,S.orbit n w)) ⟨hz,h.1 n le_rfl⟩).continuousAt.comp
      (x := (z,w)) (f := fun p : ℂ × ℂ => (p.1,S.orbit n p.2))
      (continuousAt_fst.prodMk (h.1.analytic.continuousAt.comp (x := (z,w)) continuousAt_snd))
  filter_upwards [hc.eventually (ho.mem_nhds h.2),
    continuous_snd.continuousAt.eventually h.1.near] with p hp h'
  exact ⟨h',hp⟩

end Data

end
end ANNS.ChapterIV.Suspension
