module

public import ANNS.ChapterIII.FiberUnitaryPowers

/-! # ANNS III.2.205–207. Uniqueness of the local scalar primitives in every nontrivial degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}

theorem hol_sub {B : ComplexGeometry.Atlas X} (hf : Hol B U f) (hg : Hol B U g) :
    Hol B U (fun i x => f i x - g i x) := by
  intro i x hx
  have h : AnalyticAt ℂ (f i ∘ (B.chart x).e.symm) ((B.chart x).e x) := hf i x hx
  exact h.sub (hg i x hx)

variable [CompactSpace X] [ConnectedSpace X] {B : ComplexGeometry.Atlas X}

theorem vanish (hu : iSup U = ⊤) (ha : Closed a) (hn : classOf hu a ha ≠ 0)
    (hf : Hol B U f)
    (eq : ∀ i j x, x ∈ U i → x ∈ U j → transition a i j x * f j x = f i x) :
    ∀ i x, x ∈ U i → f i x = 0 := by
  have hc : ∀ x, ∃ i, x ∈ U i := fun x => Opens.mem_iSup.mp (by rw [hu]; trivial)
  obtain ⟨Q⟩ := refinement B U hc
  obtain ⟨L,_,p⟩ := Q.scaled_gauge
  have hd : Residual U (transition a) f 0 := by
    intro i j x hi hj
    rw [eq _ _ _ hi hj,sub_self,norm_zero]
  obtain ⟨hb,C,d,h⟩ := p _ _ _ (unitary a) hf le_rfl hd
  intro i x hx
  by_contra hne
  have hs : 0 < supNorm U f := (norm_pos_iff.mpr hne).trans_le (norm_le_sup hb hx)
  rw [mul_zero] at h
  have e : C = 0 := (nonpos_of_mul_nonpos_left h hs).antisymm d.1
  rw [e] at d
  obtain ⟨b,hb',he,s⟩ := lift_on_refinement Q hu ha d zero_le_one
  rw [zero_div] at s
  obtain rfl := small_zero s
  exact hn (by rw [← he,class_zero,map_zero])

theorem primitive_unique (hu : iSup U = ⊤) (ha : Closed a) (hn : classOf hu a ha ≠ 0)
    (hf : Hol B U f) (hg : Hol B U g)
    (eq : ∀ i j x, x ∈ U i → x ∈ U j →
      transition a i j x * f j x - f i x = transition a i j x * g j x - g i x) :
    ∀ i x, x ∈ U i → f i x = g i x := by
  have he (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      transition a i j x * (f j x - g j x) = f i x - g i x := by
    rw [mul_sub]
    apply sub_eq_zero.mp
    calc
      _ = (transition a i j x * f j x - f i x) -
          (transition a i j x * g j x - g i x) := by abel
      _ = 0 := sub_eq_zero.mpr (eq i j x hi hj)
  exact fun i x hx => sub_eq_zero.mp (vanish hu ha hn (hol_sub hf hg) he i x hx)

theorem coefficient_vanish (hu : iSup U = ⊤) (ha : Closed a) (n : ℤ)
    (hn : n • classOf hu a ha ≠ 0) (hf : Hol B U f)
    (eq : ∀ i j x, x ∈ U i → x ∈ U j → f j x = transition a i j x ^ n * f i x) :
    ∀ i x, x ∈ U i → f i x = 0 := by
  apply vanish hu (closed_power ha (-n)) _ hf
  · intro i j x hi hj
    rw [transition_power,eq i j x hi hj,zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ (transition_ne _ _ _ _))]
  rw [class_power,neg_smul,neg_ne_zero]
  exact hn

end ANNS.ChapterIII.FiberExpansion
