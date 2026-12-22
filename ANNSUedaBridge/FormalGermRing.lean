module

public import ANNSUedaBridge.FormalGermValue

/-! # ANNS IV.6.15, arbitrary dimension. Algebra of holomorphic representatives in the actual local ring -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

theorem good_mul (hf : L.Good f x) (hg : L.Good g x) : L.Good (f*g) x :=
  AnalyticAt.mul hf hg

theorem good_sub (hf : L.Good f x) (hg : L.Good g x) : L.Good (f-g) x :=
  AnalyticAt.sub hf hg

theorem good_div (hf : L.Good f x) (hg : L.Good g x) (h : g x ≠ 0) : L.Good (f/g) x := by
  exact AnalyticAt.div hf hg (by
    change g ((L.chart x).e.symm ((L.chart x).e x)) ≠ 0
    rwa [(L.chart x).e.left_inv (L.mem x)])

theorem germ_one : germ L x 1 = 1 := by
  have k := germ_at (L:=L) (U:=⊤) (f:=1) (x:=x) (fun _ _ => analyticAt_const) trivial
  exact k.trans (map_one (germAt L.object (x:=x) (U:=⊤) trivial))

theorem germ_mul (hf : L.Good f x) (hg : L.Good g x) :
    germ L x (f*g) = germ L x f * germ L x g := by
  let U := domain L f ⊓ domain L g
  have a : ∀ y ∈ U,L.Good f y := fun _ h => h.1
  have b : ∀ y ∈ U,L.Good g y := fun _ h => h.2
  have i : x ∈ U := ⟨hf,hg⟩
  rw [germ_at a i,germ_at b i,germ_at (f:=f*g)
    (U:=U) (fun y h => good_mul (a y h) (b y h)) i]
  exact map_mul (germAt L.object i) (L.ofGood _ f a) (L.ofGood _ g b)

theorem germ_sub (hf : L.Good f x) (hg : L.Good g x) :
    germ L x (f-g) = germ L x f - germ L x g := by
  let U := domain L f ⊓ domain L g
  have a : ∀ y ∈ U,L.Good f y := fun _ h => h.1
  have b : ∀ y ∈ U,L.Good g y := fun _ h => h.2
  have i : x ∈ U := ⟨hf,hg⟩
  rw [germ_at a i,germ_at b i,germ_at (f:=f-g)
    (U:=U) (fun y h => good_sub (a y h) (b y h)) i]
  exact map_sub (germAt L.object i) (L.ofGood _ f a) (L.ofGood _ g b)

theorem germ_div_mul (hf : L.Good f x) (hg : L.Good g x) (h : g x ≠ 0) :
    germ L x (f/g) * germ L x g = germ L x f := by
  rw [← germ_mul (good_div hf hg h) hg]
  apply germ_congr (good_mul (good_div hf hg h) hg)
  filter_upwards [hg.continuousAt.eventually_ne h] with y hy
  exact div_mul_cancel₀ _ hy

theorem germ_unit (hf : L.Good f x) (h : f x ≠ 0) : IsUnit (germ L x f) :=
  isUnit_of_mul_isUnit_right (x:=germ L x (1/f)) (by
    rw [germ_div_mul (f:=1) analyticAt_const hf h,germ_one]
    exact isUnit_one)

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
