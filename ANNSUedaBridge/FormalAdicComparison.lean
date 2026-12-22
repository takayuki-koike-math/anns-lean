module

public import ANNSUedaBridge.FormalAdicStalk
public import ANNSUedaBridge.FormalAdicPowers

/-! # ANNS IV.2.18. Equality of projection kernels with the powers of the extended ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

namespace OpenTower
open Oka.Grauert Oka.Stein

theorem good_of_stein (h : IsComplexSpace R) (hj : J.IsCoherent)
    (s : SteinOpen (ThickModel.functions h) B)
    (f : Fin m → Ringed.Sections R.space B)
    (gen : ∀ y (hy : y ∈ B), J.atPoint y = generatedAt (R:=R) f hy) : Good J B where
  finite := by
    rw [span_sections h s hj f gen]
    exact Submodule.fg_span (finite_range f)
  powers n := power_sections h s hj f gen (n+1)
  lifts := lift_thick h s hj

/-- The neighborhood can be chosen independently of the jet order. -/
theorem basis (h : IsComplexSpace R) (hj : J.IsCoherent) : Basis J := by
  intro x A hx
  obtain ⟨W,w,m,f,t⟩ := J.finite_iff.mp hj.1 x
  obtain ⟨B,i,b,s⟩ := ThickModel.atlas h x (W ⊓ A) ⟨w,hx⟩
  have j : B ≤ W := i.trans inf_le_left
  refine ⟨B,b,i.trans inf_le_right,good_of_stein h hj s (shrinkTuple j f) ?_⟩
  intro y hy
  rw [generatedAt_shrink]
  exact t y (j hy)

end OpenTower

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

/-- Equality of stalk ideals, with no assumption that completion
commutes with the stalk functor. -/
theorem projection_kernel (p : J.base) (n : ℕ) :
    RingHom.ker (reduction J p n) = extended J p ^ (n+1) :=
  (OpenTower.basis h hj).kernel p n

theorem projection_kernel_map (p : J.base) (n : ℕ) :
    RingHom.ker (reduction J p n) =
      ((J.atPoint p.val) ^ (n+1)).map (Model.entry J p) := by
  rw [projection_kernel h hj, extended, Ideal.map_pow]

theorem extended_eq_zero_kernel (p : J.base) :
    extended J p = RingHom.ker (reduction J p 0) := by
  rw [projection_kernel h hj, Nat.zero_add, pow_one]

theorem kernel_intrinsic_le (p : J.base) (n : ℕ) :
    RingHom.ker (reduction J p n) ≤ vanishingIdeal J p ^ (n+1) := by
  rw [projection_kernel h hj, extended_eq_zero_kernel h hj]
  exact Ideal.pow_right_mono (at_intrinsic J h hj p 0) (n+1)

theorem kernel_intrinsic_eq (p : J.base) (hr : (J.atPoint p.val).IsRadical) (n : ℕ) :
    RingHom.ker (reduction J p n) = vanishingIdeal J p ^ (n+1) :=
  le_antisymm (kernel_intrinsic_le h hj p n) (intrinsic_of_radical h hj p hr n)

/-- For nonradical ideals the result is local cofinality in both directions. -/
theorem comparable (p : J.base) (n : ℕ) :
    ∃ m : ℕ, ∀ᶠ q in 𝓝 p, vanishingIdeal J q ^ (m+1) ≤ RingHom.ker (reduction J q n) ∧
      RingHom.ker (reduction J q n) ≤ vanishingIdeal J q ^ (n+1) := by
  obtain ⟨m,t⟩ := intrinsic_near h hj p n
  exact ⟨m,t.mono fun q e => ⟨e,kernel_intrinsic_le h hj q n⟩⟩

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
