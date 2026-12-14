module

public import ANNS.ChapterI.GeodesicSprayCoordinates
public import ANNS.ChapterI.SmoothLocalInverse

/-! # I.8.3–6. Affine reparametrization of second-order integral curves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth second-order equation, homogeneous in the velocity. -/
structure Spray (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen : IsOpen domain
  accel : E → E → E
  smooth : ContDiffOn ℝ ∞ (uncurry accel) (domain ×ˢ univ)
  homogeneous : ∀ x ∈ domain, ∀ (v : E) (c : ℝ), accel x (c • v)=c • c • accel x v

def scale (c : ℝ) (z : E × E) : E × E := (z.1,c • z.2)

theorem smooth_scale (c : ℝ) : ContDiff ℝ ∞ (scale (E:=E) c) :=
  contDiff_fst.prodMk (contDiff_snd.const_smul c)

theorem scale_inverse {c : ℝ} (hc : c ≠ 0) (z : E × E) : scale c (scale c⁻¹ z)=z :=
  Prod.ext rfl (smul_inv_smul₀ hc _)

namespace Spray

variable (S : Spray E)

def field (z : E × E) : E × E := (z.2,S.accel z.1 z.2)

theorem field_smooth : ContDiffOn ℝ ∞ S.field (S.domain ×ˢ univ) :=
  contDiffOn_snd.prodMk S.smooth

theorem field_zero {x : E} (hx : x ∈ S.domain) : S.field (x,0)=0 := by
  have hh := S.homogeneous x hx 0 0
  simp only [zero_smul] at hh
  exact Prod.ext rfl hh

def Solves (γ : ℝ → E × E) (t : ℝ) : Prop :=
  (γ t).1 ∈ S.domain ∧ HasDerivAt γ (S.field (γ t)) t

variable {S} {γ η : ℝ → E × E} {t : ℝ}

theorem Solves.position (hs : S.Solves γ t) :
    HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hs.2

theorem Solves.velocity (hs : S.Solves γ t) :
    HasDerivAt (fun s ↦ (γ s).2) (S.accel (γ t).1 (γ t).2) t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hs.2

theorem Solves.rescale {c : ℝ} (hs : S.Solves γ (c*t)) :
    S.Solves (fun u ↦ scale c (γ (c*u))) t := by
  have hd : HasDerivAt (fun s ↦ c*s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ⟨hs.1,?_⟩
  change HasDerivAt _ (c • (γ (c*t)).2,S.accel (γ (c*t)).1 (c • (γ (c*t)).2)) t
  rw [S.homogeneous _ hs.1]
  exact (hs.position.scomp t hd).prodMk ((hs.velocity.scomp t hd).const_smul c)

theorem unique {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hγ : ∀ s ∈ I, S.Solves γ s) (hη : ∀ s ∈ I, S.Solves η s)
    (ht : t ∈ I) (he : γ t=η t) : EqOn γ η I :=
  LocalFlows.eqOn_of_eq (S.isOpen.prod isOpen_univ) (S.field_smooth.of_le (by simp)) ho hc
    (fun s hs ↦ ⟨⟨(hγ s hs).1,mem_univ _⟩,(hγ s hs).2⟩)
    (fun s hs ↦ ⟨⟨(hη s hs).1,mem_univ _⟩,(hη s hs).2⟩) ht he

theorem stationary {x : E} (hx : x ∈ S.domain) (t : ℝ) :
    S.Solves (fun _ ↦ (x,0)) t := by
  refine ⟨hx,?_⟩
  rw [S.field_zero hx]
  exact hasDerivAt_const _ _

end Spray

open GeodesicSprayCoordinates in
def fromCoefficients {n : ℕ} {Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Coordinates n)} (hU : IsOpen U)
    (hΓ : ∀ k i j,ContDiffOn ℝ ∞ (fun x ↦ Γ x k i j) U) : Spray (Coordinates n) where
  domain := U
  isOpen := hU
  accel := acceleration Γ
  smooth := (spray_smooth hΓ).snd
  homogeneous := by
    intro x _ v c
    ext k
    simp only [acceleration,Pi.smul_apply,smul_eq_mul,mul_neg,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end ANNS.NormalGeometry
