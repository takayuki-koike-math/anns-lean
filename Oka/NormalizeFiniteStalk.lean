module

public import Oka.NormalizeStalkNormalization

/-! Finiteness and a regular common denominator over the actual structure stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

/-- Finiteness as a module over the unaltered structure stalk. -/
theorem finite_stalk (a : Atlas A) (p : X) :
    Module.Finite (baseStalk A p) (imageStalk A p) := by
  obtain ⟨_,Z,u,v,m⟩ := exists_model a p
  let r : baseStalk A p ≃+* Third.LocalRing Z (u p) := m.baseEquiv
  let s : imageStalk A p ≃+* Third.WeakLocal Z (u p) := m.imageEquiv a
  let j := algebraMap (Third.LocalRing Z (u p)) (Third.WeakLocal Z (u p))
  have he : algebraMap (baseStalk A p) (imageStalk A p) =
      s.symm.toRingHom.comp (j.comp r.toRingHom) := by
    apply RingHom.ext
    intro x
    exact (s.eq_symm_apply).mpr (m.scalar a x)
  rw [← RingHom.finite_algebraMap,he]
  exact s.symm.finite.comp ((RingHom.finite_algebraMap.mpr
    (Third.weak_finite m.atPoint.analytic)).comp r.finite)

/-- A common denominator, regular even in the presence of zero divisors. -/
theorem stalk_denominator (a : Atlas A) (p : X) :
    ∃ d ∈ nonZeroDivisors (baseStalk A p),
      ∀ z : imageStalk A p, ∃ b, z * scalarAt A p d = scalarAt A p b := by
  obtain ⟨_,Z,u,v,m⟩ := exists_model a p
  obtain ⟨d,hd,e⟩ := Third.weak_denominator m.atPoint.analytic
  let r : baseStalk A p ≃+* Third.LocalRing Z (u p) := m.baseEquiv
  refine ⟨r.symm d,?_,?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors r.symm]
    exact ⟨d,hd,rfl⟩
  intro z
  obtain ⟨b,hb⟩ := e (m.imageEquiv a z)
  refine ⟨r.symm b,(m.imageEquiv a).injective ?_⟩
  rw [map_mul,m.scalar,m.scalar]
  simpa only [r,RingEquiv.apply_symm_apply] using hb
end Oka.Grauert.Normalize
