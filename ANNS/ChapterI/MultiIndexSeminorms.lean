module

public import ANNS.ChapterI.MultiIndexPartials

/-! # The exact multiindex seminorm family in ANNS I.6.41 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology NNReal
open scoped ContDiff

namespace ANNS.SmoothFunctions
open ANNS.SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
variable (b : Module.Basis (Fin n) ℝ E) {U : Set E} (hU : IsOpen U) (K : CompactCover U)

/-- Coordinate derivatives indexed by ordinary natural-number multiindices of exact degree m. -/
def multiIndexJet (j m : ℕ) : Functions U →ₗ[ℂ] C(K.sets j, MultiIndex n m → ℂ) where
  toFun f := ⟨fun x α ↦ coordinateJet b hU K j m f x (canonicalDirections α),
    continuous_pi (fun α ↦ (continuous_apply (canonicalDirections α)).comp
      (coordinateJet b hU K j m f).continuous)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    funext α
    change coordinateJet b hU K j m (f + g) x _ = _
    simp only [map_add, ContinuousMap.add_apply, Pi.add_apply]
    rfl
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    funext α
    change coordinateJet b hU K j m (c • f) x _ = _
    simp only [map_smul, ContinuousMap.smul_apply, Pi.smul_apply]
    rfl

/-- These jet entries are the actual standard-order coordinate partial derivatives. -/
theorem multiIndexJet_apply (j m : ℕ) (f : Functions U) (x : K.sets j) (α : MultiIndex n m) :
    multiIndexJet b hU K j m f x α = coordinatePartial b α f.val x.val := by
  change iteratedFDerivWithin ℝ m f.val U x.val (b ∘ canonicalDirections α) = _
  rw [iteratedFDerivWithin_of_isOpen m hU (K.subset j x.property)]
  exact (partial_eq_iteratedFDeriv b hU f.property.1 α (K.subset j x.property)).symm

def multiIndexSeminorm (i : ℕ × ℕ) : Seminorm ℂ (Functions U) :=
  (normSeminorm ℂ C(K.sets i.1, MultiIndex n i.2 → ℂ)).comp (multiIndexJet b hU K i.1 i.2)

/-- Repeated words and canonical multiindices give exactly the same supremum, not just bounds. -/
theorem multiIndexSeminorm_eq_coordinateSeminorm (i : ℕ × ℕ) :
    multiIndexSeminorm b hU K i = coordinateSeminorm b hU K i := by
  ext f
  change ‖multiIndexJet b hU K i.1 i.2 f‖ = ‖coordinateJet b hU K i.1 i.2 f‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro α
    exact (norm_le_pi_norm (coordinateJet b hU K i.1 i.2 f x) (canonicalDirections α)).trans
      ((coordinateJet b hU K i.1 i.2 f).norm_coe_le_norm x)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    have heq : coordinateJet b hU K i.1 i.2 f x v =
        multiIndexJet b hU K i.1 i.2 f x (wordIndex v) := by
      rw [multiIndexJet_apply]
      change iteratedFDerivWithin ℝ i.2 f.val U x.val (b ∘ v) = _
      rw [iteratedFDerivWithin_of_isOpen i.2 hU (K.subset i.1 x.property)]
      exact iteratedFDeriv_eq_partial b hU f.property.1 v (K.subset i.1 x.property)
    rw [heq]
    exact (norm_le_pi_norm (multiIndexJet b hU K i.1 i.2 f x) (wordIndex v)).trans
      ((multiIndexJet b hU K i.1 i.2 f).norm_coe_le_norm x)

/-- ANNS rho_{nu,j}: all canonical multiindex derivatives of total degree at most j. -/
def annsSeminorm (i : ℕ × ℕ) : Seminorm ℂ (Functions U) :=
  (Finset.range (i.2 + 1)).sup (fun m ↦ multiIndexSeminorm b hU K (i.1, m))

theorem annsSeminorm_eq (i : ℕ × ℕ) :
    annsSeminorm b hU K i = upToCoordinateSeminorm b hU K i := by
  simp only [annsSeminorm, upToCoordinateSeminorm, multiIndexSeminorm_eq_coordinateSeminorm]

/-- The exact ANNS canonical multiindex family generates the topology already proved Fréchet/Montel. -/
theorem withANNSseminorms : WithSeminorms
    (show (ℕ × ℕ) → Seminorm ℂ (Space hU K) from annsSeminorm b hU K) := by
  have heq : annsSeminorm b hU K = upToCoordinateSeminorm b hU K :=
    funext (annsSeminorm_eq b hU K)
  rw [heq]
  exact withUpToCoordinateSeminorms b hU K

end ANNS.SmoothFunctions
