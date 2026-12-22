module

public import ANNS.ChapterIII.ExponentialAddition

/-! # ANNS III.2.137. The kernel on germs via an invertible divided difference -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

def slopeSection (a : ℂ) : (Atlas.domain lineDomain).Ring ⊤ :=
  (Atlas.domain lineDomain).ofGood ⊤ (fun x ↦ dslope e0 a (x.val 0)) (fun x _ ↦
    (Atlas.domain_iff (u := fun z : H 1 ↦ dslope e0 a (z 0)) (fun _ ↦ rfl)).mpr
      (((e0_analytic _).dslope a).comp (Oka.Grauert.Coordinate.analytic_coord 0 x.val)))

theorem slope_product (a : ℂ) :
    (coord lineDomain 0 - (show (Atlas.domain lineDomain).Ring ⊤ from lineSpace.scalar a)) * slopeSection a =
      eSection - (show (Atlas.domain lineDomain).Ring ⊤ from lineSpace.scalar (e0 a)) := by
  apply Subtype.ext
  funext v
  exact sub_smul_dslope e0 a (v.val.val 0)

theorem slope_unit (p : lineDomain) :
    IsUnit (globalGerm lineSpace p (slopeSection (p.val 0))) := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← lineSpace.germValue_eq_zero]
  have he : lineSpace.germValue p (globalGerm lineSpace p (slopeSection (p.val 0))) =
      dslope e0 (p.val 0) (p.val 0) := Atlas.value (slopeSection (p.val 0)) ⟨p,trivial⟩
  have hd : HasDerivAt e0 (e0 (p.val 0) * (1 * period)) (p.val 0) :=
    ((hasDerivAt_id' _).mul_const _).cexp
  rw [he,dslope_same,hd.deriv,one_mul]
  exact mul_ne_zero (Complex.exp_ne_zero _) period_ne

theorem Graph.difference {z w : LocalRing R x} (g : Graph z w) :
    ∃ u : LocalRing R x, IsUnit u ∧
      (z - scalar R x (R.germValue x z)) * u = w - scalar R x (e0 (R.germValue x z)) := by
  obtain ⟨p,φ,hφ,hc,rfl,rfl⟩ := g
  refine ⟨_,(slope_unit p).map φ,?_⟩
  have hs : ((show Sections lineSpace.space ⊤ from coord lineDomain 0) -
      lineSpace.scalar (p.val 0)) * (show Sections lineSpace.space ⊤ from slopeSection (p.val 0)) =
      (show Sections lineSpace.space ⊤ from eSection) - lineSpace.scalar (e0 (p.val 0)) :=
    slope_product _
  have he := congrArg φ (congrArg (globalGerm lineSpace p) hs)
  rw [value_map φ hc,coord_value,← hc,← hc]
  simp only [scalar,RingHom.comp_apply,map_mul,map_sub] at he ⊢
  exact he

theorem Graph.kernel {z w : LocalRing R x} (g : Graph z w) :
    w = 1 ↔ ∃ a : ℤ, z = scalar R x a := by
  obtain ⟨u,hu,he⟩ := g.difference
  constructor
  · intro hw
    have h1 := g.value.symm
    rw [hw,map_one] at h1
    obtain ⟨a,ha⟩ := (ANNS.LineClass.exp_one_iff _).mp (Units.ext h1)
    refine ⟨a,?_⟩
    rw [h1,hw,map_one,sub_self,ha] at he
    exact sub_eq_zero.mp (hu.mul_right_cancel (he.trans (zero_mul u).symm))
  rintro ⟨a,rfl⟩
  have ha : e0 a = 1 := congrArg Units.val (ANNS.LineClass.exp_int a)
  rw [scalar_value,ha,map_one,sub_self,zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem exp_zero (h : IsComplexSpace R) :
    exp h (0 : Sections R.space U) = 1 := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  change germAt R hp _ = germAt R hp (1 : Sections R.space U)
  rw [map_one]
  apply (on_exp h 0 ⟨p,hp⟩).kernel.mpr
  exact ⟨0,by rw [Int.cast_zero,map_zero,map_zero]⟩

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
