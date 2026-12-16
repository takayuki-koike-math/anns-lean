module

public import Oka.SteinSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Bounded local embedding dimension. Exceptional parameter sets in the construction
of a proper mapping are controlled by the real Hausdorff dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}
open Module


/-- The bound is on the size of local coordinate systems, not on the number of
global sections or on the size of a simultaneous coordinate system on a compact. -/
def LocalDimensionLE (A : Functions X) (d : ℕ) :=
  ∀ x : X, ∃ (I : Type) (_ : Fintype I) (s : I → A.Global)
    (U : Opens X), x ∈ U ∧ A.Coordinates s U ∧ Fintype.card I ≤ d

theorem complex_card [Fintype I] : finrank ℝ (I → ℂ) = 2 * Fintype.card I := by
  rw [finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem dim_local_image (D : LocalDimensionLE A d) (hk : IsCompact K)
    [Fintype I] (g : I → A.Global) {L : Set X} (hl : L ⊆ K)
    (v : (I → ℂ) → V) (hv : ∀ x ∈ L, DifferentiableAt ℝ v (A.tuple g x)) :
    dimH ((v ∘ A.tuple g) '' L) ≤ ↑(2*d) := by
  have local_dim (x : X) :
      ∃ U : Opens X, x ∈ U ∧ dimH ((v ∘ A.tuple g) '' (L ∩ U)) ≤ ↑(2*d) := by
    obtain ⟨T,ft,s,W,hx,hs,hd⟩ := D x
    choose f hf he using fun i => hs.repr x hx ⊤ trivial (g i)
    let F := fun z i => f i z
    have ha : AnalyticAt ℂ F (A.tuple s x) := AnalyticAt.pi hf
    have eq : ∀ᶠ y in 𝓝 x, F (A.tuple s y) = A.tuple g y :=
      (eventually_all.mpr he).mono fun y hy => funext fun i => (hy i trivial).symm
    obtain ⟨U,hu,ho,hux⟩ := mem_nhds_iff.mp
      (eq.and (((A.tuple_cont s).tendsto x).eventually ha.eventually_analyticAt))
    have h : DifferentiableOn ℝ (v ∘ F) (A.tuple s '' (L ∩ U)) := by
      rintro _ ⟨y,⟨hy,hU⟩,rfl⟩
      have hvy : DifferentiableAt ℝ v (F (A.tuple s y)) := (hu hU).1.symm ▸ hv y hy
      exact (hvy.comp _ ((hu hU).2.differentiableAt.restrictScalars ℝ)).differentiableWithinAt
    refine ⟨⟨U,ho⟩,hux,?_⟩
    apply le_trans (b := dimH ((v ∘ F) '' (A.tuple s '' (L ∩ U))))
    · apply dimH_mono
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,⟨y,hy,rfl⟩,congrArg v (hu hy.2).1⟩
    · apply h.dimH_image_le.trans
      apply (dimH_mono (subset_univ _)).trans
      rw [Real.dimH_univ_eq_finrank,complex_card]
      exact_mod_cast Nat.mul_le_mul_left 2 hd
  choose U hu h using local_dim
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  apply le_trans (b := dimH (⋃ x : t, (v ∘ A.tuple g) '' (L ∩ (U x.val : Set X))))
  · apply dimH_mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (ht (hl hx))
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,x,⟨hx,hxp⟩,rfl⟩
  · rw [dimH_iUnion]
    exact iSup_le fun x => h _

end Oka.Stein
