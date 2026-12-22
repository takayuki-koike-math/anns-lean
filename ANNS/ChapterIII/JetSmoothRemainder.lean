module

public import ANNS.ChapterIII.JetAnalyticOrder

/-! # ANNS V.4.8. Smooth remainders in powers of the real normal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1960000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable {f g w : X → ℂ}

/-- Smoothness at a point in every admitted chart. -/
def Nice (A : Atlas X) (f : X → ℂ) (x : X) : Prop :=
  ∀ a : Chart X, A.Admits a → x ∈ a.e.source → ContDiffAt ℝ ∞ (f ∘ a.e.symm) (a.e x)

namespace Nice

theorem of_good (h : A.Good f x) : Nice A f x := by
  intro a ha hx
  have hh : AnalyticAt ℂ (f ∘ a.e.symm) (a.e x) := (good_iff ha hx).mp h
  exact hh.contDiffAt.restrict_scalars ℝ

theorem congr (h : Nice A f x) (he : f =ᶠ[𝓝 x] g) : Nice A g x :=
  fun _ ha hx => (h _ ha hx).congr_of_eventuallyEq (he.symm.comp_tendsto (_root_.OpenPartialHomeomorph.tendsto_symm _ hx))

theorem add (h : Nice A f x) (h' : Nice A g x) : Nice A (fun y => f y + g y) x :=
  fun _ ha hx => (h _ ha hx).add (h' _ ha hx)

theorem mul (h : Nice A f x) (h' : Nice A g x) : Nice A (fun y => f y * g y) x :=
  fun _ ha hx => (h _ ha hx).mul (h' _ ha hx)

theorem conjugate (h : Nice A f x) : Nice A (fun y => conj (f y)) x :=
  fun a ha hx => Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp (a.e x)
    (h a ha hx)

theorem continuousAt (h : Nice A f x) : ContinuousAt f x := by
  let a := A.chart x
  apply ((h a (A.admits_chart x) (A.mem x)).continuousAt.comp
    (a.e.continuousAt (A.mem x))).congr_of_eventuallyEq
  filter_upwards [a.e.open_source.eventually_mem (A.mem x)] with y hy
  simp only [Function.comp_apply,a.e.left_inv hy]

end Nice

/-- The degree counts factors of the normal variable or its conjugate.
All coefficients are smooth across the hypersurface. -/
inductive Remainder (A : Atlas X) (w : X → ℂ) (x : X) : ℕ → (X → ℂ) → Prop
  | smooth {f : X → ℂ} (hf : Nice A f x) : Remainder A w x 0 f
  | step {k : ℕ} {f : X → ℂ} (hf : Remainder A w x k f) :
      Remainder A w x (k+1) (fun y => w y * f y)
  | add {k : ℕ} {f g : X → ℂ} (hf : Remainder A w x k f) (hg : Remainder A w x k g) :
      Remainder A w x k (fun y => f y + g y)
  | conjugate {k : ℕ} {f : X → ℂ} (hf : Remainder A w x k f) :
      Remainder A w x k (fun y => conj (f y))
  | congr {k : ℕ} {f g : X → ℂ} (hf : Remainder A w x k f) (he : f =ᶠ[𝓝 x] g) :
      Remainder A w x k g

namespace Remainder

theorem nice (h : Remainder A w x k f) (hw : Nice A w x) : Nice A f x := by
  induction h with
  | smooth h => exact h
  | step _ ih => exact hw.mul ih
  | add _ _ ih ig => exact ih.add ig
  | conjugate _ ih => exact ih.conjugate
  | congr _ he ih => exact ih.congr he

theorem mul (h : Remainder A w x k f) (hg : Nice A g x) :
    Remainder A w x k (fun y => f y * g y) := by
  induction h generalizing g with
  | smooth h => exact .smooth (h.mul hg)
  | step _ ih =>
    apply (ih hg).step.congr
    exact Eventually.of_forall fun y => (mul_assoc _ _ _).symm
  | add _ _ ih ig =>
    apply ((ih hg).add (ig hg)).congr
    exact Eventually.of_forall fun y => (add_mul _ _ _).symm
  | conjugate _ ih =>
    apply (ih hg.conjugate).conjugate.congr
    exact Eventually.of_forall fun y => by simp only [map_mul,starRingEnd_self_apply]
  | congr _ he ih =>
    exact (ih hg).congr (he.mono fun _ e => congrArg (· * _) e)

theorem power (hw : Nice A w x) (le : k ≤ m) (hf : Nice A f x) :
    Remainder A w x k (fun y => w y ^ m * f y) := by
  induction k generalizing m with
  | zero =>
    apply smooth
    have ht : Nice A (fun y => w y ^ m) x :=
      fun _ ha hx => (hw _ ha hx).pow _
    exact ht.mul hf
  | succ k ih =>
    obtain _ | m := m
    · omega
    apply (ih (Nat.le_of_succ_le_succ le)).step.congr
    exact Eventually.of_forall fun _ => by simp only [pow_succ',mul_assoc]

theorem of_dvdAt (hw : Nice A w x) (h : DvdAt A w k f x) : Remainder A w x k f := by
  obtain ⟨g,hg,he⟩ := h
  exact (power hw le_rfl (Nice.of_good hg)).congr (he.mono fun _ e => e.symm)

end Remainder

end ANNS.ChapterIII.NormalJet
