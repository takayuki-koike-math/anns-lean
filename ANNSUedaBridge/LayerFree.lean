module

public import ANNSUedaBridge.LayerGenerator

/-! # ANNS IV.6.13. The local generator has zero annihilator on the reduced center. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

variable (A : Cover C J Ω) (i : J)

variable (j : U ≤ patch A i)
include j

theorem frame_product (n : ℕ) (r : S U 0) (q : U) (t : Stalk q.val.val)
    (ht : FormalCoefficient.quotient q.val 0 t = r.val q) :
    (r • ((degree C n).resHom (homOfLE j) (generator A i n)) : H U n).val q =
      FormalCoefficient.quotient q.val (n+1) ((germ A i q.val.val (j q.property))^(n+1)*t) := by
  rw [smul_lift r _ q t ht,map_mul,mul_comm]
  exact congrArg (· * FormalCoefficient.quotient q.val (n+1) t)
    (generator_value A i n ⟨q.val,j q.property⟩)

theorem free (h : interior C = ∅) (n : ℕ) (r : S U 0)
    (hr : (r • (degree C n).resHom (homOfLE j) (generator A i n) : H U n) = 0) : r = 0 := by
  apply Subtype.ext
  funext q
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (r.val q)
  have e := (frame_product A i j n r q t ht).symm.trans
    (congrArg (fun a : H U n => a.val q) hr)
  have he : (germ A i q.val.val (j q.property))^(n+1)*t ∈ ideal C q.val.val ^ (n+1+1) := Ideal.Quotient.eq_zero_iff_mem.mp e
  have h0 := (Line.GlobalJet.cancel_power _ _
    (A.generates i _ ⟨q.val.property,j q.property⟩)
    (cancel_germ h A i _ (j q.property)) t (n+1)).mp he
  change r.val q = 0
  rw [← ht,Ideal.Quotient.eq_zero_iff_mem,zero_add,pow_one]
  exact h0

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
