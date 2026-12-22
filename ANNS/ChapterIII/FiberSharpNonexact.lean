module

public import ANNS.ChapterIII.FiberForcedCoefficient

/-! # ANNS III.2.207–208. A Laurent primitive cannot exist beyond the critical radius. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

variable [CompactSpace X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a) (hn : ¬ IsOfFinAddOrder (classOf hu a ha))

include hn in
theorem nonexact (h : Admissible A t) (r : Radial A)
    (s : Threshold k (forced (error a) t) ρ) (hw : w ∈ A) (hρ : ρ < ‖w‖) :
    ¬ Overlap.Exact B a A (series a t) := by
  rintro ⟨v,sol⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu];trivial)
  apply (primitive_radius s i x).2 w hρ
  have q := (r.sum ((sol.1 i).fiber hi) hw).summable.comp_injective
    (show Function.Injective (fun n : ℕ => (n:ℤ)) from by intro i j h;exact Int.ofNat_injective h)
  refine q.congr_atTop ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [Function.comp_apply,forced_coefficient hu ha hn h r sol hm hi,zpow_natCast]

include hn in
theorem outside (h : Admissible A t) (r : Radial D) (d : D ≤ A)
    (s : Threshold k (forced (error a) t) ρ) (hw : Radius D R) (hρ : ρ < R) :
    ¬ Overlap.Exact B a D (series a t) :=
  nonexact hu ha hn (h.restrict d) r s hw.2 (by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw.1])

include hn in
theorem everywhere (h : Admissible A t) (r : Radial D) (d : D ≤ A)
    (s : Threshold k (forced (error a) t) 0) :
    ¬ Overlap.Exact B a D (series a t) :=
  outside hu ha hn h r d s r.base r.base.1

end ANNS.ChapterIII.FiberExpansion.Sharp

