module

public import ANNS.ChapterI.GermHolomorphic
public import Mathlib.Algebra.Ring.TransferInstance

/-! # I.9.2(i) — representatives on open subsets of the original domain
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

variable {c : ℂ}

variable {U : Set ℂ}

structure Section (U : Set ℂ) (c : ℂ) where
  V : Set ℂ
  subset : V ⊆ U
  opened : IsOpen V
  mem : c ∈ V
  f : ℂ → ℂ
  holo : DifferentiableOn ℂ f V

namespace Section

variable (a b : Section U c)

theorem analytic : AnalyticAt ℂ a.f c := a.holo.analyticAt (a.opened.mem_nhds a.mem)
def toGerm := germ a.analytic

theorem eq_iff : a.toGerm = b.toGerm ↔
    ∃ V : Set ℂ, V ⊆ a.V ∩ b.V ∧ IsOpen V ∧ c ∈ V ∧ EqOn a.f b.f V := by
  rw [toGerm,toGerm,germ_eq]
  constructor
  · intro h
    obtain ⟨V,hV,ho,hc⟩ := _root_.mem_nhds_iff.mp
      (inter_mem ((a.opened.inter b.opened).mem_nhds ⟨a.mem,b.mem⟩) h)
    exact ⟨V,fun x hx ↦ (hV hx).1,ho,hc,fun x hx ↦ (hV hx).2⟩
  · rintro ⟨V,_,ho,hc,he⟩
    filter_upwards [ho.mem_nhds hc] with z hz using he hz

def plus : Section U c :=
  ⟨a.V ∩ b.V,inter_subset_left.trans a.subset,a.opened.inter b.opened,
    ⟨a.mem,b.mem⟩,a.f+b.f,(a.holo.mono inter_subset_left).add (b.holo.mono inter_subset_right)⟩

def times : Section U c :=
  ⟨a.V ∩ b.V,inter_subset_left.trans a.subset,a.opened.inter b.opened,
    ⟨a.mem,b.mem⟩,a.f*b.f,(a.holo.mono inter_subset_left).mul (b.holo.mono inter_subset_right)⟩

theorem onto (h : U ∈ 𝓝 c) : Surjective (toGerm (U := U) (c := c)) := by
  intro x
  obtain ⟨f,hf,rfl⟩ := represent x
  obtain ⟨V,hV,ho,hc⟩ := _root_.mem_nhds_iff.mp (inter_mem h hf.eventually_analyticAt)
  exact ⟨⟨V,fun _ hx ↦ (hV hx).1,ho,hc,f,fun z hz ↦
    (show AnalyticAt ℂ f z from (hV hz).2).differentiableAt.differentiableWithinAt⟩,rfl⟩

end Section

variable (h : U ∈ 𝓝 c)

def Stalk (_h : U ∈ 𝓝 c) := Quotient (Setoid.ker (Section.toGerm (U := U) (c := c)))

def mk (h : U ∈ 𝓝 c) : Section U c → Stalk h := Quotient.mk _

theorem mk_eq (a b : Section U c) :
    mk h a = mk h b ↔ ∃ V : Set ℂ, V ⊆ a.V ∩ b.V ∧ IsOpen V ∧ c ∈ V ∧ EqOn a.f b.f V :=
  (show mk h a = mk h b ↔ a.toGerm = b.toGerm from Quotient.eq).trans (a.eq_iff b)

def identify : Stalk h ≃ O c := Equiv.ofBijective (Quotient.lift Section.toGerm
    (fun _ _ he ↦ he)) (by
  constructor
  · intro a b
    exact Quotient.inductionOn₂ a b fun _ _ he ↦ Quotient.sound he
  · intro x
    obtain ⟨a,rfl⟩ := Section.onto h x
    exact ⟨mk h a,rfl⟩)

instance : CommRing (Stalk h) := (identify h).commRing

def stalkEquiv : Stalk h ≃+* O c := (identify h).ringEquiv

theorem stalk_mk (a : Section U c) : stalkEquiv h (mk h a) = a.toGerm := rfl

theorem mk_plus (a b : Section U c) : mk h (a.plus b) = mk h a + mk h b := by
  apply (stalkEquiv h).injective
  rw [map_add]
  exact germ_add a.analytic b.analytic

theorem mk_times (a b : Section U c) : mk h (a.times b) = mk h a * mk h b := by
  apply (stalkEquiv h).injective
  rw [map_mul]
  exact germ_mul a.analytic b.analytic

end ANNS.HolomorphicGerm
