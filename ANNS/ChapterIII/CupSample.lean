module

public import ANNS.ChapterIII.CupEuclideanRetractDerivative
public import ANNS.ChapterIII.CupNetChoice
public import ANNS.ChapterIII.CupNetPacking
public import ANNS.ChapterIII.CupFigureAvoidance
public import ANNS.ChapterIII.CupNetLimit
public import ANNS.ChapterIII.CupLocalParameters

/-! # Dense samples with stable lifted independence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open Figure NetPacking

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Separated initial sites and a perturbation on the embedded manifold.
Local independence of lifted points is enforced before taking any limit. -/
structure Sample (S : Set E) (p : ℕ) (δ t : ℝ) where
  P : Finset E
  f : E → E
  pos : 0 < t
  site : ∀ x ∈ P, f x ∈ S
  close : ∀ x ∈ P, dist x (f x) ≤ t/4
  net : ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ t
  separate : ∀ Q : Finset E, Q ⊆ P → Q.Nonempty → Q.card ≤ p+2 →
    (∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ 12*t) →
      ∃ x ∈ Q, ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧ δ ≤ |L (lift (t⁻¹ • (f x - x)))| ∧
        ∀ y ∈ Q, y ≠ x → L (lift (t⁻¹ • (f y - x))) = 0

namespace Sample
variable {S : Set E} {δ t : ℝ} (B : Sample S p δ t)

/-- An open thickening of the nearest-site regions by a second-order error. -/
def Active (x a : E) : Prop :=
  a ∈ B.P ∧ dist (B.f a) x < 2*t ∧ ∀ y ∈ B.P, dist (B.f a) x < dist (B.f y) x + t^2

omit [FiniteDimensional ℝ E] in
theorem open_active (a : E) : IsOpen (Set.ofPred fun x : E => B.Active x a) := by
  by_cases ha : a ∈ B.P
  · have h : IsOpen (⋂ y ∈ B.P, Set.ofPred fun x : E => dist (B.f a) x < dist (B.f y) x + t^2) :=
      isOpen_biInter_finset fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)
    have h' := (isOpen_lt (f := fun x => dist (B.f a) x)
      (g := fun _ => 2*t) (by fun_prop) continuous_const).inter h
    simpa only [Active,ha,true_and,Set.ofPred_and,Set.ofPred_forall] using h'
  · simp [Active,ha]

omit [FiniteDimensional ℝ E] in
theorem active_cover (x : E) (hx : x ∈ S) : ∃ a : B.P, B.Active x a := by
  obtain ⟨y,hy,h⟩ := B.net x hx
  obtain ⟨a,ha,hm⟩ := B.P.exists_min_image (fun a => dist (B.f a) x) ⟨y,hy⟩
  refine ⟨⟨a,ha⟩,ha,lt_of_le_of_lt (hm y hy) ?_,fun j hj =>
    lt_of_le_of_lt (hm _ hj) (lt_add_of_pos_right _ (pow_pos B.pos _))⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_triangle _ y _) (by linarith [B.close y hy,B.pos])

end Sample

namespace SmoothRetract
variable {b : A.Pure n} (R : SmoothRetract b E)

theorem samples [CompactSpace M] (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Sample (range R.emb) (2*n) δ t) := by
  have hs := isCompact_range R.continuous_emb
  obtain ⟨N,hN⟩ := exists_net hs
  have hd (y : E) (hy : y ∈ range R.emb) : ∀ᶠ z in 𝓝 y, R.proj z ∈ range R.emb :=
    Eventually.of_forall fun z => ⟨R.ret z,rfl⟩
  have he (y : E) (hy : y ∈ range R.emb) : R.proj y = y := by
    obtain ⟨x,rfl⟩ := hy
    exact congrArg _ (R.left x)
  obtain ⟨δ,hδ,H⟩ := uniform_avoidance (G:=R.proj) hs
    (fun _ hy => R.contDiffAt_proj hy) he hd
    (fun _ hy => by rw [R.finrank_range_fderiv_proj hy]; omega) (2^N)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,H] with t ht h
  obtain ⟨P,hP,hn,_,hb⟩ := hN t ht
  obtain ⟨f,hf,hl⟩ := exists_perturbation (p:=2*n) (G:=R.proj) P hP hb
    (fun _ hy => R.fderiv_proj_idempotent hy)
    (fun _ hy => (R.finrank_range_fderiv_proj hy).ge) h
  exact ⟨⟨P,f,ht,fun _ hx => (hf _ hx).1,fun _ hx => (hf _ hx).2,hn,hl⟩⟩

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
