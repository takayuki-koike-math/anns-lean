module

public import ANNS.ChapterI.EllipticBesselStage

/-! # Local L² potentials for arbitrary LF distributions

Pass to the image of the Bessel operator, extend by Hahn–Banach, then use Riesz representation. The same positive exponent works for all components.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


open TopologicalSpace

theorem represent_dominated {X H : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : X →ₗ[ℂ] H) (T : X →ₗ[ℂ] ℂ) {c : ℝ} (hc : ∀ f,‖T f‖ ≤ c * ‖L f‖) :
    ∃ u : H,∀ f,T f = inner ℂ u (L f) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  have he (z : LinearMap.range L) : L (g z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg z)
  let ψ := (T.comp g).mkContinuous c fun z ↦ by
    simpa only [LinearMap.comp_apply,he,Submodule.norm_coe] using hc (g z)
  obtain ⟨φ,hφ,_⟩ := exists_extension_norm_eq (LinearMap.range L) ψ
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective φ
  refine ⟨u,fun f ↦ ?_⟩
  have hp : T (f - g (L.rangeRestrict f)) = 0 := by
    apply norm_le_zero_iff.mp
    apply (hc _).trans
    rw [map_sub,he,show (L.rangeRestrict f).val = L f from rfl,sub_self,norm_zero,mul_zero]
  rw [map_sub,sub_eq_zero] at hp
  exact hp.trans (hφ (L.rangeRestrict f)).symm

abbrev LocalDistribution (U : Opens (Chart n)) := TestFunctions.Space U →L[ℂ] ℂ

def distributionValue {U : Opens (Chart n)} (T : LocalDistribution U)
    (f : Chart n → ℂ) : ℂ := by
  classical
  exact if h : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U then
    T ⟨f,h.1,h.2.1,h.2.2⟩ else 0

theorem distributionValue_test {U : Opens (Chart n)} (T : LocalDistribution U)
    (f : TestFunctions.Space U) : distributionValue T f = T f := by
  unfold distributionValue
  rw [dite_eq_left ⟨f.contDiff,f.hasCompactSupport,f.tsupport_subset⟩]
  rfl

theorem local_potentials {U : Opens (Chart n)} (T : Fin r → LocalDistribution U)
    (K : Compacts (Chart n)) (hK : (K : Set (Chart n)) ⊆ U) :
    ∃ k : ℕ,0 < k ∧ ∃ u : Fin r → L2Chart n,
      ∀ a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → tsupport f ⊆ K →
        distributionValue (T a) f = testPair (u a) (besselPower k f) := by
  let L := ContinuousLinearMap.pi (fun a ↦ (T a).comp (TestFunctions.inclusion U hK))
  obtain ⟨k,hk,c,_,hc⟩ := distribution_finite_order K L
  choose u hu using fun a : Fin r ↦ represent_dominated (stageBessel K k)
    ((T a).comp (TestFunctions.inclusion U hK)).toLinearMap (c := c)
    (fun f ↦ (norm_le_pi_norm (L f) a).trans (hc f))
  refine ⟨k,hk,u,?_⟩
  intro a f hf hs
  let v : SmoothSupported.Space K :=
    ⟨f,hf,fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))⟩
  change distributionValue (T a) (TestFunctions.inclusion U hK v) = _
  rw [distributionValue_test]
  exact (hu a v).trans (testPair_eq_inner (v := u a) EventuallyEq.rfl
    (jet_value (besselCut k (stageCut K v)))).symm

end ANNS.EllipticLocal
