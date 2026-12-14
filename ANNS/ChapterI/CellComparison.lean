module

public import ANNS.ChapterI.CellGroupoid
public import ANNS.ChapterI.CellGluing

/-! # Comparing path transports by vertex values
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X G ι : Type*} [TopologicalSpace X] [Group G] {a b c : I}
    {w v : (I → X) → G} {p : I → X} {U : ι → Set X}

def Related (w v : (I → X) → G) (d : X → G) : Prop :=
  ∀ p : I → X,Continuous p → w p * d (p 1) = d (p 0) * v p

theorem related_of_local {d : X → G} (hw : FlatOn univ w) (hv : FlatOn univ v)
    {S : ι → Set X} (ho : ∀ i,IsOpen (S i)) (hc : ∀ x,∃ i,x ∈ S i)
    (hl : ∀ i,∀ p : I → X,Continuous p → (∀ t,p t ∈ S i) →
      w p * d (p 1) = d (p 0) * v p) : Related w v d := by
  intro p hp
  suffices h : w (seg p 0 1) * d (p 1) = d (p 0) * v (seg p 0 1) by rwa [seg_full] at h
  apply cut_induction (S := fun i ↦ p ⁻¹' S i) (fun i ↦ (ho i).preimage hp) (fun s ↦ hc (p s))
    (fun t ↦ w (seg p 0 t) * d (p t) = d (p 0) * v (seg p 0 t))
  · rw [seg_id,hw.const _ trivial,hv.const _ trivial,one_mul,mul_one]
  intro a b hab i hi ha
  have e := hl i _ (continuous_seg hp a b) (fun t ↦ hi (seg_mem hab t))
  rw [seg_one,seg_zero] at e
  rw [← hw.cut hp (fun _ ↦ trivial) 0 a b,mul_assoc,e,← mul_assoc,ha,mul_assoc,
    hv.cut hp (fun _ ↦ trivial)]

theorem Related.loop {d : X → G} (h : Related w v d) {x : X} (hx : d x = 1) (p : Path x x) :
    w p = v p := by
  have e := h p p.continuous
  rwa [p.source,p.target,hx,one_mul,mul_one] at e

/-- Trivial holonomy on all based loops gives an endpoint primitive. -/
theorem primitive [PathConnectedSpace X] (o : X) (hw : FlatOn univ w)
    (h : ∀ p : Path o o,w p = 1) :
    ∃ d : X → G, d o = 1 ∧ ∀ p : I → X,Continuous p → w p * d (p 1) = d (p 0) := by
  obtain ⟨s,hs⟩ := paths_from o
  refine ⟨fun x ↦ (w (s x))⁻¹,by simp [hs,hw.refl],?_⟩
  intro p hp
  let γ : Path (p 0) (p 1) := ⟨⟨p,hp⟩,rfl,rfl⟩
  have e := h (((s _).trans γ).trans (s _).symm)
  rw [hw.trans,hw.trans,hw.symm,mul_assoc] at e
  exact eq_inv_of_mul_eq_one_right e

theorem Related.hom_eq {o : X} {s : ∀ x,Path o x} (hs : s o = Path.refl o)
    {φ ψ : Pi1 X o →* G} {d : X → G}
    (h : Related (readPath s φ) (readPath s ψ) d) (hd : d o = 1) : φ = ψ := by
  ext x
  obtain ⟨p,rfl⟩ := FlatOn.loop_exists x
  rw [← readPath_loop s hs,← readPath_loop s hs]
  exact h.loop hd p

theorem slide {a b c d e i j k l m : G}
    (h : a * d = c * b) (h' : e * l = k * i) (ha : a * m = j * e) :
    b * (d⁻¹ * m * l) = (c⁻¹ * j * k) * i := by
  rw [← inv_mul_eq_iff_eq_mul.mpr h,← mul_assoc,← mul_assoc]
  group
  rw [mul_assoc _ a m,ha]
  simp only [mul_assoc,h']

theorem slide_back {a b c d e i j k l m : G}
    (h : a * d = c * b) (h' : e * l = k * i) (ha : b * m = j * i) :
    a * (d * m * l⁻¹) = (c * j * k⁻¹) * e := by
  rw [← mul_assoc,← mul_assoc,h,mul_assoc c b m,ha,← inv_mul_eq_iff_eq_mul.mpr h']
  group

end ANNS.AlgebraicTopology.Cell
