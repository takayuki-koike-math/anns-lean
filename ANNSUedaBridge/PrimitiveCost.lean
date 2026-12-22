module

public import Mathlib.Analysis.Normed.Operator.Banach

/-! # ANNS IV.3.5–9. The quotient infimum and the best constant (289) -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Best
variable {A : Type*} {G : Type*}

/-- Data of (289).  The relation specifies precisely which *bounded*
primitives are allowed.  Cochains need not have unique representatives. -/
structure Problem (A : Type*) (G : Type*) where
  exactSet : Set G
  primitive : G → A → Prop
  source : A → ℝ
  target : G → ℝ
  source_nonneg : ∀ g a, primitive g a → 0 ≤ source a
  target_nonneg : ∀ g ∈ exactSet, 0 ≤ target g

namespace Problem
variable (P : Problem A G) {g : G} {a : A} {K : ℝ}

def costs (g : G) : Set ℝ := P.source '' {a | P.primitive g a}

def price (g : G) : ℝ := sInf (P.costs g)

def ratios : Set ℝ := insert 0
  {x | ∃ g ∈ P.exactSet, 0 < P.target g ∧ x = P.price g / P.target g}

def kappa : ℝ := sSup P.ratios

def C : ℝ := max 1 P.kappa

def Bound (K : ℝ) : Prop :=
  ∀ g ∈ P.exactSet, ∃ a,P.primitive g a ∧ P.source a ≤ K * P.target g

def FiniteCost : Prop := ∃ K : ℝ, 0 < K ∧ P.Bound K

theorem one_le : 1 ≤ P.C := le_max_left _ _

theorem pos : 0 < P.C := zero_lt_one.trans_le P.one_le

theorem zero_ratio : (0 : ℝ) ∈ P.ratios := mem_insert _ _

theorem below (g : G) : BddBelow (P.costs g) := by
  refine ⟨0,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact P.source_nonneg g a ha

theorem cost_mem (ha : P.primitive g a) : P.source a ∈ P.costs g := ⟨a,ha,rfl⟩

theorem price_le (ha : P.primitive g a) : P.price g ≤ P.source a :=
  csInf_le (P.below g) (P.cost_mem ha)

theorem ratio_mem (hg : g ∈ P.exactSet) (hp : 0 < P.target g) :
    P.price g / P.target g ∈ P.ratios :=
  mem_insert_of_mem _ ⟨g,hg,hp,rfl⟩

theorem upper (hk : 0 ≤ K) (h : P.Bound K) : K ∈ upperBounds P.ratios := by
  rintro x hx
  rcases hx with rfl|⟨g,hg,t,rfl⟩
  · exact hk
  obtain ⟨a,ha,e⟩ := h g hg
  exact (div_le_iff₀ t).mpr ((P.price_le ha).trans e)

theorem kappa_le (hk : 0 ≤ K) (h : P.Bound K) : P.kappa ≤ K :=
  csSup_le ⟨0,P.zero_ratio⟩ (P.upper hk h)

theorem bound_C (hk : 0 ≤ K) (h : P.Bound K) : P.C ≤ max 1 K :=
  max_le_max le_rfl (P.kappa_le hk h)

theorem bounded (h : P.FiniteCost) : BddAbove P.ratios := by
  obtain ⟨k,e,t⟩ := h
  exact ⟨k,P.upper e.le t⟩

theorem nonneg (h : P.FiniteCost) : 0 ≤ P.kappa :=
  le_csSup (P.bounded h) P.zero_ratio

theorem price_bound (h : P.FiniteCost) (hg : g ∈ P.exactSet) (hp : 0 < P.target g) :
    P.price g ≤ P.C * P.target g := by
  have e : P.price g / P.target g ≤ P.kappa :=
    le_csSup (P.bounded h) (P.ratio_mem hg hp)
  exact (div_le_iff₀ hp).mp (e.trans (le_max_right _ _))

end Problem
end Best
end
end ANNS.ChapterIV.JetTopology
