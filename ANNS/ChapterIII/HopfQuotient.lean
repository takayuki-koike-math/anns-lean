module

public import ANNS.ChapterIII.HopfPolar

/-! # ANNS III.2.129. Identifying the dilation quotient with the sphere times the circle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

theorem cover_iff (x y : ℝ) : circleCover x = circleCover y ↔ ∃ k : ℤ, y = x+k := by
  rw [eq_comm,circleCover,circleCover,Circle.exp_eq_exp]
  apply exists_congr
  intro k
  rw [mul_comm (k : ℝ) (2 * Real.pi),← mul_add,
    mul_left_cancel_iff_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]

def cylinder : C(S × ℝ,S × Circle) :=
  ⟨Prod.map id circleCover,continuous_id.prodMap circleCover_covering.continuous⟩

theorem cylinder_quotient : IsQuotientMap cylinder :=
  ((Homeomorph.refl S).isOpenMap.prodMap circleCover_covering.isOpenMap).isQuotientMap
    cylinder.continuous ((Function.surjective_id).prodMap circleCover_surjective)

def orbitMap (ha : 0 < a) (hb : a < 1) : C(P,S × Circle) :=
  cylinder.comp ⟨(chart ha hb).symm,(chart ha hb).symm.continuous⟩

theorem orbitMap_chart (v : S) (t : ℝ) :
    orbitMap ha hb (chart ha hb (v,t)) = (v,circleCover t) := by
  change cylinder ((chart ha hb).symm (chart ha hb (v,t))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

abbrev Space (ha : 0 < a) (hb : a < 1) := Quotient (Setoid.ker (orbitMap ha hb))

def homeo : Space ha hb ≃ₜ S × Circle :=
  (show IsQuotientMap (orbitMap ha hb) from
    cylinder_quotient.comp (chart ha hb).symm.isQuotientMap).homeomorph

theorem orbit_iff (x y : P) :
    (Quotient.mk (Setoid.ker (orbitMap ha hb)) x = Quotient.mk _ y) ↔
    ∃ k : ℤ, y.val = a^k • x.val := by
  rw [Quotient.eq]
  change orbitMap ha hb x = orbitMap ha hb y ↔ _
  obtain ⟨v,t,rfl⟩ := exists_chart ha hb x
  obtain ⟨w,u,rfl⟩ := exists_chart ha hb y
  rw [orbitMap_chart,orbitMap_chart,Prod.mk.injEq,cover_iff]
  constructor
  · rintro ⟨rfl,k,rfl⟩
    exact ⟨k,translate ha hb v t k⟩
  · rintro ⟨k,h⟩
    have he := (chart ha hb).injective (Subtype.ext (h.trans (translate ha hb v t k).symm))
    exact ⟨(congrArg Prod.fst he).symm,k,congrArg Prod.snd he⟩

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
