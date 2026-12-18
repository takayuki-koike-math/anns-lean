module

public import Oka.ProjectiveFamilyDivision
public import Oka.GrauertDegreeZero

/-! Extension of sections from a slice and identification of the kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


variable {U V W : Opens Total} {p : Base}

theorem project_division (s : Coeff A.R U)
    (zero : ∀ x : U, π x.val = p → A.ev x s = 0)
    (x : Total) (hx : x ∈ U) :
    ∃ (V : Opens Total) (i : V ≤ U), x ∈ V ∧ ∃ d : Coeff A.R V,
      ρ A.R le_top (z p) * d = ρ A.R i s := by
  by_cases e : π x = p
  · exact local_division s zero x hx e
  have hn : A.ev ⟨x,hx⟩ (ρ A.R le_top (z p)) ≠ 0 := by
    rw [z_value]
    exact sub_ne_zero.mpr (fun h => e (Subtype.ext h))
  obtain ⟨V,i,hv,d,hd⟩ := local_unit totalAtlas hx hn
  rw [rr] at hd
  have eq : ρ A.R le_top (z p) * d = d * ρ A.R le_top (z p) := by
    apply A.ext
    intro y
    rw [map_mul,map_mul,mul_comm]
  exact ⟨V,i,hv,d * ρ A.R i s,by rw [← mul_assoc,eq,hd,one_mul]⟩

abbrev restrictTo (p : Base) := pullUnit (sliceMap p)

theorem vanishes_iff (s : Coeff A.R U) :
    pull (sliceMap p).ringMap U s = 0 ↔ ∀ x : U, π x.val = p → A.ev x s = 0 := by
  constructor
  · intro h x e
    subst p
    have hv := (sliceMap (π x.val)).ev s ⟨fst x.val,x.property⟩
    rw [h,map_zero] at hv
    exact hv.symm
  · intro h
    apply O.ext
    intro y
    rw [(sliceMap p).ev,map_zero]
    exact h _ rfl

/-- Local extensions agree with pullback along the first projection on the slice. -/
theorem extend_section (t : Coeff O.R (pre (slice p) U)) (x : Total) (hx : x ∈ U) :
    ∃ (V : Opens Total) (i : V ≤ U), x ∈ V ∧ ∃ s : Coeff A.R V,
      pull (sliceMap p).ringMap V s = ρ O.R (pre_le (slice p) i) t := by
  by_cases h : π x = p
  · subst p
    let D := pre (slice (π x)) U
    let V := U ⊓ pre fst D
    let j : V ≤ pre fst D := inf_le_right
    refine ⟨V,inf_le_left,⟨hx,hx⟩,ρ A.R j (pull firstMap.ringMap D t),O.ext ?_⟩
    intro y
    rw [(sliceMap (π x)).ev,A.res,firstMap.ev,O.res]
    rfl
  · let V := U ⊓ pre π (⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩ : Opens Base)
    refine ⟨V,inf_le_left,⟨hx,h⟩,0,O.ext ?_⟩
    intro y
    exact (show False from y.property.2 (show π (slice p y.val) = p from rfl)).elim

end Oka.Grauert.ProjectiveFamily
