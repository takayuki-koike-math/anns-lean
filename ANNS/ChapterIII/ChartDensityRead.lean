module

public import ANNS.ChapterIII.LocalReadout

/-! # ANNS III.2.107. Pairing with a compactly supported test and incorporating the volume density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

theorem point_off {v u : P.MixedForm ⊤} (hs : Supported u K ∨ Supported v K)
    {x : X} (hx : x ∉ K) : point g h u v x = 0 :=
  Carried.value_zero g (Supported.pair h (hs.imp (fun e ↦ Supported.symbol g e Natural.star) id)) x hx

def densityRead (a : P.Inside ⊤) (v : Tests P p q) : Tests P p q →ₗ[ℂ] H a.val.dim → ℂ where
  toFun u z := (factor g a.val.e z : ℂ) * point g h u.val v.val (a.val.e.symm z)
  map_add' u w := by
    funext z
    exact (congrArg _ (point_add g h u.val w.val v.val (a.val.e.symm z))).trans
      (mul_add _ _ _)
  map_smul' c u := by
    funext z
    exact (congrArg _ (point_smul g h u.val v.val c (a.val.e.symm z))).trans
      (mul_left_comm _ _ _)

theorem densityRead_fn {v : Tests P p q} (hs : Supported v.val K) (u : Tests P p q) :
    ChartFunction a K (densityRead g h a v u) where
  smooth :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((factor_smooth g a.val.admitted).mono inter_subset_left)).mul
      (value_smooth g (h.pair (starE g P ⊤ u.val) v.val) a)
  vanish _ _ hz := mul_eq_zero_of_right _ (point_off g h (Or.inr hs) hz)

theorem energy_continuous (a : P.Inside ⊤) (v : Tests P p q) :
    ContinuousOn (energy g h a v) a.val.domain :=
  ((factor_smooth g a.val.admitted).continuousOn.mul
    ((Complex.continuous_re.comp (point_continuous g h v.val v.val)).comp_continuousOn
      a.val.e.continuousOn_symm)).mono inter_subset_left

theorem densityRead_bound (v u : Tests P p q) (z : H a.val.dim) :
    ‖densityRead g h a v u z‖ ^ 2 ≤ energy g h a v z * energy g h a u z := by
  let x := a.val.e.symm z
  have he := norm_inner_le_norm (𝕜 := ℂ) (atFibre g h p q x v) (atFibre g h p q x u)
  rw [atFibre_inner] at he
  have hw := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,atFibre_norm_sq,atFibre_norm_sq] at hw
  change ‖(factor g a.val.e z : ℂ) * point g h u.val v.val x‖ ^ 2 ≤ _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg (factor g a.val.e z))).trans_eq
    (by unfold energy x; ring)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem exists_densityRead (hk : IsCompact K) (ha : K ⊆ a.val.base)
    (v : Tests P p q) (hs : Supported v.val K) :
    ∃ T : L2Forms g h p q →L[ℂ] L a.val.dim, ∀ u : Tests P p q,
      T (embed g h p q u) =ᵐ[MeasureTheory.volume] clip a (densityRead g h a v u) := by
  refine make_readout g h _ hk ha (densityRead_fn g h hs) ?_
  obtain ⟨C,hC⟩ := (image_compact hk ha).exists_bound_of_continuousOn
    ((energy_continuous g h a v).mono (image_sub ha))
  refine ⟨max C 0,le_max_right _ _,fun u z hz hK ↦ ?_⟩
  have ht := hC z ⟨_,hK,a.val.e.right_inv hz.1⟩
  exact (densityRead_bound g h v u z).trans (mul_le_mul_of_nonneg_right
    ((le_trans (Real.le_norm_self _) ht).trans (le_max_left _ _))
    (mul_nonneg (factor_pos g a.val.admitted hz.1).le (Complex.nonneg_iff.mp (point_ge _ _ _ _)).1))

def read (hk : IsCompact K) (ha : K ⊆ a.val.base) (v : Tests P p q) (hs : Supported v.val K) :=
  (exists_densityRead g h hk ha v hs).choose

theorem read_ae (hk : IsCompact K) (ha : K ⊆ a.val.base) (v : Tests P p q)
    (hs : Supported v.val K) (u : Tests P p q) :
    read g h hk ha v hs (embed g h p q u) =ᵐ[MeasureTheory.volume] clip a (densityRead g h a v u) :=
  (exists_densityRead g h hk ha v hs).choose_spec u

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
