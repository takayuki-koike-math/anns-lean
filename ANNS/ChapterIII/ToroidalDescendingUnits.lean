module

public import ANNS.ChapterIII.ToroidalDeckAction

/-! # ANNS III.2.202. Descending an invariant ratio and comparing the line classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}

variable {C D : Cycle (structureAtlas R θ) U} {F G : Factor (periods a θ)}
variable {S : Frames C} {T : Frames D}


variable {W : Opens (Space R θ)}

def descended (R : Windows a) (θ : ℝ) (f : E → ℂ) (x : Space R θ) : ℂ :=
  f (proj_surj R θ x).choose

def Invariant (W : Opens (Space R θ)) (f : E → ℂ) : Prop :=
  ∀ x,proj R θ x ∈ W → ∀ k, f (x + periods a θ k) = f x

theorem Invariant.value (h : Invariant W f) (hx : proj R θ x ∈ W) :
    descended R θ f (proj R θ x) = f x := by
  obtain ⟨k,hk⟩ := (proj_eq R θ).mp (proj_surj R θ (proj R θ x)).choose_spec.symm
  rw [descended,hk,h x hx]

theorem Invariant.unit (h : Invariant W f)
    (hol : ∀ x,proj R θ x ∈ W → AnalyticAt ℂ f x)
    (nz : ∀ x,proj R θ x ∈ W → f x ≠ 0) : On (structureAtlas R θ) W (descended R θ f) := by
  constructor
  · intro z hz
    obtain ⟨x,rfl⟩ := proj_surj R θ z
    apply (good_proj R θ _ _).mpr
    apply (hol _ hz).congr
    filter_upwards [(proj_quotient R θ).continuous.continuousAt.eventually
      (W.isOpen.eventually_mem hz)] with y hy
    exact (h.value hy).symm
  intro z hz
  obtain ⟨x,rfl⟩ := proj_surj R θ z
  rw [h.value hz]
  exact nz _ hz

namespace Frames
theorem eq_of_cobordant (hu : iSup U = ⊤) (s : S.Acts F) (t : T.Acts G)
    (h : F.Cobordant G) : C.bundle hu = D.bundle hu := by
  obtain ⟨b,hb,e⟩ := h
  let w i (x : E) := S.t i x / (b x * T.t i x)
  have key (i : I) : Invariant (U i) (w i) := by
    intro x hx k
    unfold w
    rw [s k i x hx,t k i x hx,← mul_assoc,← e,mul_assoc (F.value k x),
      mul_div_mul_left _ _ ((F.hol k).2 x)]
  have u (i : I) : On (structureAtlas R θ) (U i) (descended R θ (w i)) :=
    (key i).unit (fun x hx => (S.hol i x hx).div ((hb.1 x).mul (T.hol i x hx))
      (mul_ne_zero (hb.2 x) (T.nz i x hx)))
      (fun x hx => div_ne_zero (S.nz i x hx) (mul_ne_zero (hb.2 x) (T.nz i x hx)))
  apply C.eq_of_equiv D hu
  refine ⟨_,u,fun i j z hi hj => ?_⟩
  obtain ⟨x,rfl⟩ := proj_surj R θ z
  rw [(key _).value hi,(key _).value hj]
  unfold w
  rw [S.change i j _ hi hj,T.change i j _ hi hj]
  have l := (D.unit i j).nz _ ⟨hi,hj⟩
  have m := T.nz _ _ hi
  have n := hb.2 x
  field_simp
end Frames

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
