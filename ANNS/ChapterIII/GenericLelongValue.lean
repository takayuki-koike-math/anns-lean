module

public import ANNS.ChapterIII.SiuComponents

/-! # ANNS III.2.103. The infimum along a prime divisor and its generic meaning -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

variable {ν μ : R.space → ℝ}

def weight (ν : R.space → ℝ) (P : Component R) : ℝ := sInf (ν '' P.val)

theorem le_weight (hs : ∀ x ∈ P.val,c ≤ ν x) : c ≤ weight ν P :=
  le_csInf ((Weil.Component.nonempty P).image _) (by rintro _ ⟨x,hx,rfl⟩; exact hs x hx)

theorem weight_nonneg (hn : ∀ x, 0 ≤ ν x) (P : Component R) : 0 ≤ weight ν P :=
  le_weight fun x _ ↦ hn x

theorem weight_le (hn : ∀ x, 0 ≤ ν x) (hx : x ∈ P.val) : weight ν P ≤ ν x :=
  csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact hn y⟩ (mem_image_of_mem ν hx)

theorem weight_iff (hn : ∀ x, 0 ≤ ν x) :
    c ≤ weight ν P ↔ P.val ⊆ {x | c ≤ ν x} :=
  ⟨fun he _ hx ↦ he.trans (weight_le hn hx),fun hs ↦ le_weight (fun _ hx ↦ hs hx)⟩

theorem weight_mono (hn : ∀ x, 0 ≤ μ x) (he : ∀ x ∈ P.val,μ x ≤ ν x) :
    weight μ P ≤ weight ν P :=
  le_weight fun _ hx ↦ (weight_le hn hx).trans (he _ hx)

def Generic (R : LocRingSpC) (P : Component R) (f : R.space → Prop) : Prop :=
  ∃ Z : ℕ → Set R.space, (∀ j,AnalyticSubset R (Z j) ∧ Z j ⊂ P.val) ∧
    ∀ x ∈ P.val \ ⋃ j, Z j,f x

def AnalyticLevels (R : LocRingSpC) (ν : R.space → ℝ) : Prop :=
  ∀ c : ℝ,0 < c → AnalyticSubset R {x | c ≤ ν x}

theorem generic_weight (h : IsComplexSpace R) (hn : ∀ x,0 ≤ ν x)
    (ha : AnalyticLevels R ν) (P : Component R) :
    Generic R P (fun x ↦ ν x = weight ν P) := by
  let c : ℕ → ℝ := fun j ↦ weight ν P + 1 / ((j:ℝ) + 1)
  have hc (j : ℕ) : weight ν P < c j := lt_add_of_pos_right _ (by positivity)
  refine ⟨fun j ↦ P.val ∩ {x | c j ≤ ν x},fun j ↦ ⟨?_,inter_subset_left,?_⟩,?_⟩
  · exact analytic_all.mpr fun x ↦ germs_inter h (analytic_germ P.property.1 x)
      (analytic_germ (ha _ (lt_of_le_of_lt (weight_nonneg hn P) (hc j))) x)
  · intro hs
    exact (hc j).not_ge (le_weight (fun x hx ↦ (hs hx).2))
  rintro x ⟨hx,he⟩
  refine le_antisymm ?_ (weight_le hn hx)
  by_contra! hl
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hl)
  exact he (mem_iUnion.mpr ⟨j,hx,show c j ≤ ν x by unfold c; linarith⟩)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
