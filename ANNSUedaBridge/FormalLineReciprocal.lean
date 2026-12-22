module

public import ANNSUedaBridge.FormalLineFamily
public import UedaTypeLinearization.Formal.ZeroJet

/-! # ANNS IV.6.1, IV.7.3. An everywhere nonzero finite jet is a unit on its entire center patch. -/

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

namespace Line
variable {V : Opens C} {n : ℕ}

/-- A local lift of a nowhere vanishing jet and its reciprocal.
The domain can shrink off the center, and the center patch stays the same. -/
theorem reciprocal_lift (A : Representative (E := ℂ × ℂ) C V)
    (ha : ∀ p : V, pointValue C n p.val (representativeValue A n p) ≠ 0) :
    ∃ B : Representative (E := ℂ × ℂ) C V, ∀ p : V,
      representativeValue A n p * representativeValue B n p = 1 := by
  let D := A.domain ∩ A.func ⁻¹' ({0} : Set ℂ)ᶜ
  have ho : IsOpen D := A.holomorphic.continuousOn.isOpen_inter_preimage A.isOpen
    isClosed_singleton.isOpen_compl
  have he : ∀ p : V, (p.val : X) ∈ D := fun p => ⟨A.contains p,ha p⟩
  have hn : ∀ x ∈ D, A.func x ≠ 0 := fun _ hx => hx.2
  let B : Representative (E := ℂ × ℂ) C V := {
    domain := D
    isOpen := ho
    contains := he
    func := fun x => (A.func x)⁻¹
    holomorphic := (A.holomorphic.mono inter_subset_left).inv₀ hn }
  refine ⟨B,fun p => ?_⟩
  unfold representativeValue
  rw [← map_mul,← map_one (Ideal.Quotient.mk _)]
  apply congrArg
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({(p.val : X)} : Set X), A.func y * (A.func y)⁻¹ = 1
  rw [nhdsSet_singleton]
  filter_upwards [ho.mem_nhds (he p)] with y hy
  exact mul_inv_cancel₀ (hn y hy)

theorem jet_unit (s : Section (E := ℂ × ℂ) C n V)
    (ha : ∀ p : V, pointValue C n p.val (s.val p) ≠ 0) : IsUnit s := by
  have hloc : ∀ p : V, ∃ (W : Opens C) (_ : p.val ∈ W) (i : W ⟶ V)
      (B : Representative (E := ℂ × ℂ) C W),
      ∀ q : W, s.val ⟨q.val,i.le q.property⟩ * representativeValue B n q = 1 := by
    intro p
    obtain ⟨W,hp,i,A,he⟩ := s.property p
    change representativeValue A n = (fun q : W => s.val ⟨q.val,i.le q.property⟩) at he
    have hA (q : W) : representativeValue A n q = s.val ⟨q.val,i.le q.property⟩ := by
      have e := congrFun he q
      exact e
    obtain ⟨B,hB⟩ := reciprocal_lift (n := n) A (fun q => by
      rw [hA]
      exact ha ⟨q.val,i.le q.property⟩)
    exact ⟨W,hp,i,B,fun q => by rw [← hA];exact hB q⟩
  let b := fun p : V => Ring.inverse (s.val p)
  have h : ∀ p : V, IsUnit (s.val p) := by
    intro p
    obtain ⟨W,hp,i,B,hB⟩ := hloc p
    exact (Units.mkOfMulEqOne (s.val p) _ (hB ⟨p.val,hp⟩)).isUnit
  have hb : (localPredicate (E := ℂ × ℂ) C n).pred b := by
    intro p
    obtain ⟨W,hp,i,B,hB⟩ := hloc p
    refine ⟨W,hp,i,B,?_⟩
    funext q
    let r : V := ⟨q.val,i.le q.property⟩
    exact (h r).mul_right_inj.mp ((hB q).trans (Ring.mul_inverse_cancel _ (h r)).symm)
  refine (Units.mkOfMulEqOne s ⟨b,hb⟩ ?_).isUnit
  apply Subtype.ext
  funext p
  exact Ring.mul_inverse_cancel _ (h p)

end Line

end
end ANNS.ChapterIV.SmoothCurve
