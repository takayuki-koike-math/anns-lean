module

public import ANNS.ChapterIII.RegularProjectionMass

/-! # ANNS III.2.96. The change of variables with multiplicity on one parameter chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}

/-- A chart on the regular set, written in paired real coordinates.  Only
injectivity of the parameter and the projection identities are required. -/
structure Sheet (p : ℕ) (S : Set X) (g : X → H n) where
  domain : Set (Model p)
  isOpen : IsOpen domain
  param : Model p → X
  maps : MapsTo param domain S
  inj : InjOn param domain
  frame : Model p → H p →L[ℂ] H n
  smooth : ∀ (L : H n →L[ℂ] H p), ∀ z ∈ domain,
    ContDiffAt ℝ 1 (Source.base L ∘ g ∘ param) z
  det : ∀ (L : H n →L[ℂ] H p), ∀ z ∈ domain,
    (fderiv ℝ (Source.base L ∘ g ∘ param) z).det = jac L (frame z)

namespace Sheet
variable (P : Sheet p S g)

def term (v : X → ℝ) (L : H n →L[ℂ] H p) (z : Model p) : ℝ :=
  v (P.param z) * jac L (P.frame z)

def charge (v : X → ℝ) (L : H n →L[ℂ] H p) : ℝ :=
  ∫ z in P.domain, P.term v L z

structure Accepts (v : X → ℝ) : Prop where
  cover : ∀ x ∈ S, v x ≠ 0 → x ∈ P.param '' P.domain
  nonneg : ∀ x ∈ S, 0 ≤ v x
  finite : ∀ L, IntegrableOn (P.term v L) P.domain volume

theorem charge_nonneg (hv : P.Accepts v) (L : H n →L[ℂ] H p) :
    0 ≤ P.charge v L :=
  setIntegral_nonneg P.isOpen.measurableSet (fun _ hz =>
    mul_nonneg (hv.nonneg _ (P.maps hz)) (jac_nonneg _ _))

theorem area (hv : P.Accepts v) (L : H n →L[ℂ] H p) :
    SumIntegral volume (row S (Source.base L ∘ g) (fun x => ↑(v x))) (P.charge v L) := by
  let F := Source.base L ∘ g ∘ P.param
  let w (z : Model p) : ℂ := v (P.param z)
  have he : EqOn (Slicing.weighted F w) (fun z => (P.term v L z : ℂ)) P.domain := by
    intro z hz
    unfold Slicing.weighted F term w
    rw [P.det _ _ hz,abs_of_nonneg (jac_nonneg _ _),Complex.real_smul,← Complex.ofReal_mul,mul_comm]
  have hi : IntegrableOn (Slicing.weighted F w) P.domain volume :=
    (hv.finite L).ofReal.congr (ae_restrict_of_forall_mem P.isOpen.measurableSet
      (fun _ hz => (he hz).symm))
  have h := Slicing.area P.isOpen (P.smooth L) hi
  rw [setIntegral_congr_fun P.isOpen.measurableSet he,integral_complex_ofReal] at h
  exact reindex h P.param P.inj P.maps (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x hx hn => hv.cover x hx (by simpa using hn))

end Sheet

end ANNS.ChapterIII.RegularIntegration

