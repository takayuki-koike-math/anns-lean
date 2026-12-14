module

public import ANNS.ChapterI.CousinRefinement
public import Mathlib.Tactic.Group

/-! # Gauge transformations of Cousin data, ANNS I.7.26

Continuous changes of local fiber coordinates induce actual homeomorphisms
of the glued total spaces. The proof descends a homeomorphism of chart
spaces through the stated gluing equivalence relations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (c : Cocycle ι X G)
    (ψ : ι → X → G) (hψ : ∀ i,ContinuousOn (ψ i) (c.U i))

def gauge : Cocycle ι X G where
  U := c.U
  isOpen_U := c.isOpen_U
  cover := c.cover
  transition i j x := ψ i x * c.transition i j x * (ψ j x)⁻¹
  continuousOn_transition i j :=
    ((hψ i).mono inter_subset_left |>.mul (c.continuousOn_transition i j)).mul
      ((hψ j).mono inter_subset_right).inv
  cocycle i j k x hi hj hk := by
    calc
      (ψ i x * c.transition i j x * (ψ j x)⁻¹) *
          (ψ j x * c.transition j k x * (ψ k x)⁻¹) =
        ψ i x * (c.transition i j x * c.transition j k x) * (ψ k x)⁻¹ := by group
      _ = _ := by rw [c.cocycle i j k x hi hj hk]

variable [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def chartGaugeHomeomorph (i : ι) : (c.U i × F) ≃ₜ ((c.gauge ψ hψ).U i × F) where
  toFun p := (p.1,ψ i p.1 • p.2)
  invFun p := (p.1,(ψ i p.1)⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have hi : Continuous (fun x : c.U i ↦ ψ i x) :=
      continuousOn_iff_continuous_domRestrict.mp (hψ i)
    exact continuous_fst.prodMk ((hi.comp continuous_fst).smul continuous_snd)
  continuous_invFun := by
    have hi : Continuous (fun x : c.U i ↦ ψ i x) :=
      continuousOn_iff_continuous_domRestrict.mp (hψ i)
    exact continuous_fst.prodMk ((hi.comp continuous_fst).inv.smul continuous_snd)

def chartSpaceGaugeHomeomorph :
    c.ChartSpace (F := F) ≃ₜ (c.gauge ψ hψ).ChartSpace (F := F) where
  toEquiv := Equiv.sigmaCongrRight (fun i ↦ (c.chartGaugeHomeomorph ψ hψ i).toEquiv)
  continuous_toFun := continuous_sigma fun i ↦
    continuous_sigmaMk.comp (c.chartGaugeHomeomorph ψ hψ i).continuous
  continuous_invFun := continuous_sigma fun i ↦
    continuous_sigmaMk.comp (c.chartGaugeHomeomorph ψ hψ i).symm.continuous

theorem gauge_gluingRelation (a b : c.ChartSpace (F := F)) :
    c.gluingRelation a b ↔ (c.gauge ψ hψ).gluingRelation
      (c.chartSpaceGaugeHomeomorph ψ hψ a) (c.chartSpaceGaugeHomeomorph ψ hψ b) := by
  rcases a with ⟨i,⟨⟨x,hi⟩,v⟩⟩
  rcases b with ⟨j,⟨⟨y,hj⟩,w⟩⟩
  change (x=y ∧ v=c.transition i j y • w) ↔
    (x=y ∧ ψ i x • v=(ψ i y*c.transition i j y*(ψ j y)⁻¹) • (ψ j y • w))
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    simp [mul_smul,h]
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    simpa only [mul_smul,inv_smul_smul,smul_left_cancel_iff] using h

def quotientGaugeHomeomorph : Quotient (c.gluingSetoid (F := F)) ≃ₜ
    Quotient ((c.gauge ψ hψ).gluingSetoid (F := F)) :=
  Homeomorph.Quotient.congr (c.chartSpaceGaugeHomeomorph ψ hψ) (fun a b ↦ by
    rw [c.gluingSetoid_rel,(c.gauge ψ hψ).gluingSetoid_rel]
    exact c.gauge_gluingRelation ψ hψ a b)

/-- The forward construction in I.7.26 for gauge-equivalent Cousin data. -/
def gaugeHomeomorph : c.TotalSpace (F := F) ≃ₜ (c.gauge ψ hψ).TotalSpace (F := F) :=
  c.quotientHomeomorph.symm.trans
    ((c.quotientGaugeHomeomorph ψ hψ).trans (c.gauge ψ hψ).quotientHomeomorph)

theorem gaugeHomeomorph_gluingMap (a : c.ChartSpace (F := F)) :
    c.gaugeHomeomorph ψ hψ (c.gluingMap a) =
      (c.gauge ψ hψ).gluingMap (c.chartSpaceGaugeHomeomorph ψ hψ a) := by
  change c.gaugeHomeomorph ψ hψ (c.quotientHomeomorph (Quotient.mk _ a)) = _
  simp only [gaugeHomeomorph,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

theorem gaugeHomeomorph_projection (z : c.TotalSpace (F := F)) :
    (c.gauge ψ hψ).projection (c.gaugeHomeomorph ψ hψ z) = c.projection z := by
  obtain ⟨a,rfl⟩ := c.gluingMap_surjective z
  rw [c.gaugeHomeomorph_gluingMap]
  rfl

/-- The induced bundle isomorphism has the prescribed continuous G-valued
local expression, so it preserves the G-structure. -/
theorem gaugeHomeomorph_chart (i : ι) (x : c.U i) (v : F) :
    (c.gauge ψ hψ).localTrivialization i
      (c.gaugeHomeomorph ψ hψ (c.chartLift i (x,v))) = ((x : X),ψ i x • v) := by
  have h := c.gaugeHomeomorph_gluingMap ψ hψ (F := F) ⟨i,(x,v)⟩
  change c.gaugeHomeomorph ψ hψ (c.chartLift i (x,v)) =
    (c.gauge ψ hψ).chartLift i (x,ψ i x • v) at h
  rw [h]
  have hc := (c.gauge ψ hψ).chartLift_transition i i x.2 x.2 (ψ i x • v)
  rw [(c.gauge ψ hψ).transition_self i x.2,one_smul] at hc
  exact hc

end ANNS.CousinData.Cocycle
