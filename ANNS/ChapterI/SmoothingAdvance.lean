module

public import ANNS.ChapterI.SmoothingStage

/-! # I.8.12. Advance to the next bump, keeping all overlapping charts available. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {ι : Type*}
    {f : M → N} {S : Set M} {G : Set (M × N)} {j : ι → ℕ}
    {B : ι → Set M} {n : ℕ} {H : unitInterval × M → N}

variable (b : SmoothBumpCovering ι 𝓘(ℝ,E) M univ) (a : ι → N)

def core (i : ι) : Set M := {x | (⇑(b i) : M → ℝ) =ᶠ[𝓝 x] 1}

theorem advance (hj : Injective j) (hs : IsClosed S) (hl : Extends E F f S)
    (ho : IsOpen G) (hu : ∀ x y,(x,y) ∈ G → ∀ i,x ∈ tsupport (b i) → y ∈ (C₀ (a i)).source)
    (h : Ready E F f S G j (core b) n H) :
    ∃ D,Ready E F f S G j (core b) (n+1) D ∧
      ∀ x,(∀ i,j i=n → x ∉ tsupport (b i)) → ∀ t,D (t,x)=H (t,x) := by
  by_cases hn : ∃ i,j i=n
  · obtain ⟨i,hi⟩ := hn
    have hf : Continuous (fun y ↦ H (1,y)) := h.cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨D,hd,he,hr,hg,hm⟩ := one_step (a i) (b i) ho h.good hf hs
      (h.endpoint hl) (fun x hx ↦ hu x _ (h.good x) i hx)
    refine ⟨join n H D,h.next D hd he (fun t x hx ↦ hr t x (.inl hx)) (hg 1) ?_,?_⟩
    · intro l hl x hx
      apply hm x
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with hl|hl
      · have e := hj (hl.trans hi.symm)
        subst l
        exact .inr hx
      exact .inl (h.smooth l hl x hx)
    exact fun x hx ↦ join_off n H D h.stable x (fun t ↦ hr t x (.inr (hx i hi)))
  refine ⟨H,⟨h.cont,h.zero,h.fixed,h.good,?_,?_⟩,fun _ _ _ ↦ rfl⟩
  · exact fun t ht ↦ h.stable t ((clock_step n).le.trans ht)
  intro i hi
  exact h.smooth i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun e ↦ hn ⟨i,e⟩))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [SigmaCompactSpace M] in
theorem ready_sequence {K : ι → Set M} (hf : Continuous f) (hg : ∀ x,(x,f x) ∈ G)
    (step : ∀ n H,Ready E F f S G j B n H →
      ∃ D,Ready E F f S G j B (n+1) D ∧ ∀ x,(∀ i,j i=n → x ∉ K i) → ∀ t,D (t,x)=H (t,x)) :
    ∃ R : ℕ → unitInterval × M → N,(∀ n,Ready E F f S G j B n (R n)) ∧
      ∀ n x,(∀ i,j i=n → x ∉ K i) → ∀ t,R (n+1) (t,x)=R n (t,x) := by
  let A (n : ℕ) := {H // Ready E F f S G j B n H}
  let R₀ : A 0 := ⟨f ∘ Prod.snd,hf.comp continuous_snd,fun _ ↦ rfl,fun _ _ _ ↦ rfl,hg,
    fun _ _ _ ↦ rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  let r (n : ℕ) (x : A n) : A (n+1) :=
    ⟨(step n x.val x.property).choose,(step n x.val x.property).choose_spec.1⟩
  let R : ∀ n, A n := Nat.rec R₀ r
  exact ⟨fun n ↦ (R n).val,fun n ↦ (R n).property,
    fun n ↦ (step n (R n).val (R n).property).choose_spec.2⟩

end ANNS.RelativeSmoothing
