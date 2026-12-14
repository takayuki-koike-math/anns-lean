module

public import ANNS.ChapterI.StrictLFBounded
public import ANNS.ChapterI.StrongDualTopology

/-! # ANNS I.6.49: extending operators to strong duals

Joint continuity on each stage implies continuity into the strong dual,
because every bounded set is contained in a single stage. The formal
adjoint then extends the original operator by transposition. Injectivity
of the original pairing is an explicit hypothesis of ANNS, not an axiom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function Topology

namespace ANNS.Distribution

section Pairing
variable {A D : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A] [ContinuousConstSMul ℂ A]
variable [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
variable [Module ℝ D] [IsScalarTower ℝ ℂ D]
variable (S : ℕ → Submodule ℂ D) (B : A →ₗ[ℂ] D →ₗ[ℂ] ℂ)
variable (hb : ∀ n, Continuous (fun p : A × S n ↦ B p.1 p.2.val))

/-- The pairing on a fixed stage, curried into its actual strong dual. -/
def stagePairing (n : ℕ) : A →L[ℂ] StrongDual ℂ (S n) := by
  let b : A →ₗ[ℂ] StrongDual ℂ (S n) :=
    { toFun a :=
        { toLinearMap := (B a).comp (S n).subtype
          cont := (hb n).comp (continuous_const.prodMk continuous_id) }
      map_add' a c := by ext x; exact LinearMap.congr_fun (B.map_add a c) x.val
      map_smul' c a := by ext x; exact LinearMap.congr_fun (B.map_smul c a) x.val }
  exact ⟨b, ContinuousLinearMap.continuous_of_continuous_uncurry b (hb n)⟩

variable (hfinal : StrictLF.IsFinal (fun n ↦ (S n).restrictScalars ℝ))

/-- Stagewise continuity makes each pairing functional continuous on the LF space. -/
def pairingToDual : A →ₗ[ℂ] StrongDual ℂ D where
  toFun a :=
    { toLinearMap := B a
      cont := hfinal.continuous ((B a).restrictScalars ℝ)
        (fun n ↦ (hb n).comp (continuous_const.prodMk continuous_id)) }
  map_add' a c := by ext x; exact LinearMap.congr_fun (B.map_add a c) x
  map_smul' c a := by ext x; exact LinearMap.congr_fun (B.map_smul c a) x

omit [IsTopologicalAddGroup A] [ContinuousConstSMul ℂ A] in
@[simp] theorem pairingToDual_apply (a : A) (x : D) :
    pairingToDual S B hb hfinal a x = B a x := rfl

variable [IsTopologicalAddGroup D] [ContinuousSMul ℝ D] [LocallyConvexSpace ℝ D]
variable (hm : Monotone S) (hcover : ∀ x : D, ∃ n, x ∈ S n)
variable (hc : ∀ n, IsClosed (S n : Set D))

/-- I.6.49(i): the pairing is continuous for bounded convergence, not just weak-star. -/
def strongPairing : A →L[ℂ] StrongDual ℂ D where
  toLinearMap := pairingToDual S B hb hfinal
  cont := by
    apply continuous_of_continuousAt_zero (pairingToDual S B hb hfinal)
    rw [ContinuousAt, map_zero]
    rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨K, V⟩ ⟨hK, hV⟩
    obtain ⟨n, hn⟩ := StrictLF.bounded_subset_stage
      (fun n ↦ (S n).restrictScalars ℝ) hm hcover hc hfinal (hK.restrict_scalars ℝ)
    have hpre : Bornology.IsVonNBounded ℂ ((S n).subtype ⁻¹' K) :=
      Topology.IsInducing.subtypeVal.isVonNBounded (f := (S n).subtype)
        (hK.subset (image_preimage_subset _ _))
    have hev := ContinuousLinearMap.eventually_nhds_zero_mapsTo
      (σ := RingHom.id ℂ) hpre hV
    have hs := (stagePairing S B hb n).continuous.tendsto 0
    rw [map_zero] at hs
    filter_upwards [hs hev] with a ha
    intro x hx
    exact ha (show (⟨x, hn hx⟩ : S n) ∈ (S n).subtype ⁻¹' K from hx)

@[simp] theorem strongPairing_apply (a : A) (x : D) :
    strongPairing S B hb hfinal hm hcover hc a x = B a x := rfl

/-- Injectivity follows from exactly the separation assumption stated before I.6.49. -/
theorem strongPairing_injective (hsep : Injective B) :
    Injective (strongPairing S B hb hfinal hm hcover hc) := by
  intro a b h
  apply hsep
  ext x
  exact congrArg (fun l : StrongDual ℂ D ↦ l x) h

end Pairing

section Transpose
variable {Aplus Aminus Dplus Dminus : Type*}
variable [AddCommGroup Aplus] [Module ℂ Aplus] [TopologicalSpace Aplus]
variable [AddCommGroup Aminus] [Module ℂ Aminus] [TopologicalSpace Aminus]
variable [AddCommGroup Dplus] [Module ℂ Dplus] [TopologicalSpace Dplus]
variable [AddCommGroup Dminus] [Module ℂ Dminus] [TopologicalSpace Dminus]

/-- I.6.49(ii): transposition of the formal adjoint is continuous on the strong duals. -/
def extend (adjoint : Dminus →L[ℂ] Dplus) : StrongDual ℂ Dplus →L[ℂ] StrongDual ℂ Dminus :=
  ContinuousLinearMap.precomp ℂ adjoint

@[simp] theorem extend_apply (adjoint : Dminus →L[ℂ] Dplus) (u : StrongDual ℂ Dplus) (φ : Dminus) :
    extend adjoint u φ = u (adjoint φ) := rfl

/-- I.6.49(iii): the extension agrees with the original operator under the pairings. -/
theorem extend_commutes (Iplus : Aplus →L[ℂ] StrongDual ℂ Dplus)
    (Iminus : Aminus →L[ℂ] StrongDual ℂ Dminus) (T : Aplus →L[ℂ] Aminus)
    (adjoint : Dminus →L[ℂ] Dplus)
    (h : ∀ a φ, Iminus (T a) φ = Iplus a (adjoint φ)) :
    (extend adjoint).comp Iplus = Iminus.comp T := by
  ext a φ
  exact (h a φ).symm

end Transpose
end ANNS.Distribution
