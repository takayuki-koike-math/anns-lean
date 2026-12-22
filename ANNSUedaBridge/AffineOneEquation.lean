module

public import ANNSUedaBridge.AffineInfinity
public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.ModelNullstellensatz
public import ANNS.ChapterIII.AnalyticGermPeak

/-! # ANNS V.4.10. A single equation cannot isolate a point in dimension at least two. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open AnalyticGeometry.Dimension
open scoped Weierstrass ENat

/-- This includes identically zero equations and singular fibers. -/
theorem single_bound {z : H n} {f : H n → ℂ} (h : AnalyticAt ℂ f z)
    (e : ∀ᶠ w in 𝓝 z, f w = f z → w = z) : n ≤ 1 := by
  let g := fun w => f w - f z
  have hg : AnalyticAt ℂ g z := h.sub analyticAt_const
  let a := fun _ : Fin 1 => Oka.germAt g z hg
  have ha : (Ideal.span (range a)).radical = IsLocalRing.maximalIdeal (Oka.HolGerm (H n)) := by
    apply Ideal.ext
    intro u
    obtain ⟨t,ht,rfl⟩ := Oka.exists_germAt_representative u z
    change _ ↔ ¬ IsUnit (Oka.germAt t z ht)
    rw [Oka.HolGerm.isUnit_iff_value_ne_zero,Oka.germAt_value,not_not]
    have hh := Oka.Nullstellensatz.radical_iff (fun _ : Fin 1 => g) (fun _ => hg) ht
    rw [show Ideal.span (range a) =
      Oka.Nullstellensatz.equations (fun _ : Fin 1 => g) (fun _ => hg) from rfl,hh]
    constructor
    · intro r
      exact r.self_of_nhds (fun _ => sub_self _)
    intro r
    filter_upwards [e] with w hw hzero
    rwa [hw (sub_eq_zero.mp (hzero 0))]
  have := Weierstrass.theorem_1_32 (H n)
  have h' := parameters_bound a ha
  rw [hol_dimension] at h'
  exact_mod_cast h'

end
end ANNS.ChapterV.Affine
