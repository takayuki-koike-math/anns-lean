module

public import ANNS.ChapterI.EllipticBesselRepresentation
public import ANNS.ChapterI.EllipticBesselPair

/-! # Passing from arbitrary distributions to an elliptic equation for their L² potentials

The Bessel differential operator acts on the test operator from the left. The exponent is obtained by continuity on a single compact stage.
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
variable {Ω : Opens (Chart n)} {U K : Set (Chart n)}
    {T : Fin r → LocalDistribution Ω} {g : Fin r → Chart n → ℂ}


def RepresentsOn (T : Fin r → LocalDistribution Ω) (g : Fin r → Chart n → ℂ)
    (U : Set (Chart n)) : Prop :=
  ∀ a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    distributionValue (T a) f = testPair (g a) f

def RegularAt (T : Fin r → LocalDistribution Ω) (x : Chart n) : Prop :=
  ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ ∃ g : Fin r → Chart n → ℂ,
    (∀ a,ContDiff ℝ ∞ (g a)) ∧ RepresentsOn T g W

theorem potential_recovery (hU : IsOpen U) (hx : x ∈ U) (hu : U ⊆ Ω)
    {u : Fin r → L2Chart n} (hr : SmoothNearL2 u x) {k : ℕ}
    (hp : ∀ a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → tsupport f ⊆ U →
      distributionValue (T a) f = testPair (u a) (besselPower k f)) :
    RegularAt T x := by
  obtain ⟨W,hW,hxW,b,hb,he⟩ := hr
  refine ⟨W ∩ U,hW.inter hU,⟨hxW,hx⟩,inter_subset_right.trans hu,
    fun a ↦ besselPower k (b a),fun a ↦ contDiffOn_univ.mp
      (bessel_smooth isOpen_univ (hb a).contDiffOn k),?_⟩
  intro a f hf hs ht
  rw [hp a f hf (ht.trans inter_subset_right),← bessel_adjoint (hb a) hf hs k]
  exact localized_pair (he a) ((bessel_support k _).trans (ht.trans inter_subset_left))

theorem distribution_potential (hU : IsOpen U) (hA : SmoothCoefficients U A)
    (he : SolvesByDuality U A (fun a ↦ distributionValue (T a)) g)
    {u : Fin r → L2Chart n} {k : ℕ}
    (hp : ∀ a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → tsupport f ⊆ U →
      distributionValue (T a) f = testPair (u a) (besselPower k f))
    {B : Coefficients n r (m+2*k)}
    (hb : ∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) → ∀ a,
      EqOn (runSystem B ψ a) (besselPower k (runSystem A ψ a)) U) :
    SolvesByDuality U B (fun a ↦ testPair (u a)) g := by
  intro L hl hL ψ hf hs
  rw [← he L hl hL ψ hf hs]
  apply Finset.sum_congr rfl
  intro a _
  have h0 := (run_support A hL.isClosed hs a).trans hl
  have h1 := (run_support B hL.isClosed hs a).trans hl
  dsimp only
  rw [hp a _ (hA.run_test hU hl hL hf hs a) h0,
    eq_of_carrier (hb ψ hf a) h1 ((bessel_support k _).trans h0)]

/-- Local regularity in transposed form, including order zero. -/
theorem regular_of_duality (hU : IsOpen U) (hx : x ∈ U) (hu : U ⊆ Ω)
    (h : EllipticAt A x) (hA : SmoothCoefficients U A)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U)
    (he : SolvesByDuality U A (fun a ↦ distributionValue (T a)) g) :
    RegularAt T x := by
  obtain ⟨c,_,hc,hcu,h1⟩ := cutoff_window hU (singleton_subset_iff.mpr hx) isCompact_singleton
  let V := interior {y | c y = 1}
  have hv : V ⊆ tsupport c := fun y hy ↦ subset_tsupport _ (show c y ≠ 0 by
    rw [show c y = 1 from interior_subset hy]; exact one_ne_zero)
  have hx' : x ∈ V := h1 (mem_singleton _)
  have hV : IsOpen V := isOpen_interior
  have hv' := hv.trans hcu
  obtain ⟨k,hk,u,hp⟩ := local_potentials T ⟨tsupport c,hc⟩ (hcu.trans hu)
  have ha : SmoothCoefficients V A := fun z a b ↦ (hA z a b).mono hv'
  obtain ⟨B,hB,hb,_,hell⟩ := bessel_system hV ha k
  have hp' := fun a f hf (hs : tsupport f ⊆ V) ↦ hp a f hf (hs.trans hv)
  have he' : SolvesByDuality V A (fun a ↦ distributionValue (T a)) g :=
    fun L hl ↦ he L (hl.trans hv')
  have hq := distribution_potential hV ha he' hp' hb
  exact potential_recovery hV hx' (hv'.trans hu)
    (smooth_L2_of_duality hV hx' (by omega) (hell _ hx' h) hB
      (fun a ↦ (hg a).mono hv') hq) hp'

end ANNS.EllipticLocal
