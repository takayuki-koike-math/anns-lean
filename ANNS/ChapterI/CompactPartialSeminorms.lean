module

public import ANNS.ChapterI.MultiIndexSeminorms
public import ANNS.ChapterI.SmoothCoordinateOperators

/-! # Actual partial-derivative seminorms on arbitrary compact subsets

An arbitrary compact can be adjoined to the existing compact cover. The identity
between the two genuine smooth-function spaces is continuous by the proved
closed-graph theorem. This gives continuity without assuming that the original
compact cover is increasing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions
open ANNS.SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set E} (hU : IsOpen U) (K : CompactCover U)
    (hS : IsCompact S) (hSU : S ⊆ U)

def CompactCover.prepend : CompactCover U where
  sets | 0 => S | j+1 => K.sets j
  compact | 0 => hS | j+1 => K.compact j
  subset | 0 => hSU | j+1 => K.subset j
  covers x hx := by obtain ⟨j,hj⟩ := K.covers x hx; exact ⟨j+1,hj⟩

omit [NormedSpace ℝ E] in
theorem CompactCover.prepend_coversLocally (hK : K.CoversLocally) :
    (K.prepend hS hSU).CoversLocally := by
  intro x hx
  obtain ⟨j,hj⟩ := hK x hx
  exact ⟨j+1,hj⟩

def prependIdentity (hK : K.CoversLocally) : Space hU K →L[ℂ] Space hU (K.prepend hS hSU) where
  toLinearMap := LinearMap.id
  cont := continuous_of_evaluations hU hU K (K.prepend hS hSU) hK
    (K.prepend_coversLocally hS hSU hK) LinearMap.id
    (fun x hx ↦ (evaluation hU K x hx).continuous)

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

/-- The exact C^m compact seminorm: all canonical coordinate partials up to degree m. -/
def compactCMseminorm (m : ℕ) : Seminorm ℂ (Space hU K) :=
  annsSeminorm b hU (K.prepend hS hSU) (0,m)

theorem compactCMseminorm_continuous (hK : K.CoversLocally) (m : ℕ) :
    Continuous (compactCMseminorm hU K hS hSU b m) :=
  ((withANNSseminorms b hU (K.prepend hS hSU)).continuous_seminorm (0,m)).comp
    (prependIdentity hU K hS hSU hK).continuous

/-- Unfolding the formula gives precisely the finite maximum of the compact jet norms. -/
theorem compactCMseminorm_eq (m : ℕ) :
    compactCMseminorm hU K hS hSU b m =
      (Finset.range (m+1)).sup (fun q ↦
        multiIndexSeminorm b hU (K.prepend hS hSU) (0,q)) := rfl

theorem partial_le_compactCMseminorm (f : Space hU K) (m q : ℕ) (hq : q ≤ m)
    (x : S) (α : MultiIndex d q) :
    ‖coordinatePartial b α f.val x.val‖ ≤ compactCMseminorm hU K hS hSU b m f := by
  have hx : ‖coordinatePartial b α f.val x.val‖ ≤
      multiIndexSeminorm b hU (K.prepend hS hSU) (0,q) f := by
    rw [← multiIndexJet_apply b hU (K.prepend hS hSU) 0 q f x α]
    exact (norm_le_pi_norm (multiIndexJet b hU (K.prepend hS hSU) 0 q f x) α).trans
      ((multiIndexJet b hU (K.prepend hS hSU) 0 q f).norm_coe_le_norm x)
  exact hx.trans ((Finset.le_sup (f := fun q ↦
    multiIndexSeminorm b hU (K.prepend hS hSU) (0,q))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))) f)

theorem compactCMseminorm_le_iff (f : Space hU K) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    compactCMseminorm hU K hS hSU b m f ≤ c ↔
      ∀ q ≤ m,∀ x : S,∀ α : MultiIndex d q,‖coordinatePartial b α f.val x.val‖ ≤ c := by
  constructor
  · exact fun h q hq x α ↦ (partial_le_compactCMseminorm hU K hS hSU b f m q hq x α).trans h
  · intro h
    apply Seminorm.finset_sup_apply_le hc
    intro q hq
    apply (ContinuousMap.norm_le _ hc).mpr
    intro x
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro α
    rw [multiIndexJet_apply]
    exact h q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) x α

theorem value_le_compactCMseminorm (f : Space hU K) (m : ℕ) (x : S) :
    ‖f.val x.val‖ ≤ compactCMseminorm hU K hS hSU b m f := by
  let α : MultiIndex d 0 := wordIndex (fun i : Fin 0 ↦ Fin.elim0 i)
  have h := partial_le_compactCMseminorm hU K hS hSU b f m 0 (Nat.zero_le m) x α
  rw [partial_eq_iteratedFDeriv b hU f.property.1 α (hSU x.property)] at h
  simpa only [iteratedFDeriv_zero_apply] using h

end ANNS.SmoothFunctions
