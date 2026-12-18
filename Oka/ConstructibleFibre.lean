module

public import Oka.ConstructibleGeneric

/-! All values attained over a constructible part of a fibre with proper analytic support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

def values (f : X ⟶ Y) (S : Set X) (H : X → α) (y : Y) : Set α :=
  H '' (S ∩ Fiber f.base y)

theorem values_mem (f : X ⟶ Y) (S : Set X) (H : X → α) (y : Y) (b : α) :
    b ∈ values f S H y ↔ y ∈ f.base '' (S ∩ {x | H x = b}) :=
  ⟨fun ⟨x,⟨t,e⟩,l⟩ => ⟨x,⟨t,l⟩,e⟩,fun ⟨x,⟨t,l⟩,e⟩ => ⟨x,⟨t,e⟩,l⟩⟩

theorem values_subset (f : X ⟶ Y) (S : Set X) (H : X → α) (y : Y) (A : Set α) :
    values f S H y ⊆ A ↔ y ∉ f.base '' (S ∩ {x | H x ∉ A}) := by
  refine ⟨fun i ⟨x,⟨t,l⟩,e⟩ => l (i ⟨x,⟨t,e⟩,rfl⟩),fun g => ?_⟩
  rintro _ ⟨x,⟨t,e⟩,rfl⟩
  exact by_contra fun l => g ⟨x,⟨t,l⟩,e⟩

theorem values_over (f : X ⟶ Y) (H : X → α) (i : S ⊆ E) {y : Y} (k : y ∈ D) :
    values f S H y ⊆ H '' (E ∩ f.base ⁻¹' D) :=
  image_mono fun x w => ⟨i w.1,show f.base x ∈ D from (show f.base x = y from w.2).symm ▸ k⟩

theorem Stratified.collect (s : Stratified X H) (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (i : S ⊆ E) : Stratified Y (values f S H) := by
  constructor
  · intro D c
    apply (s.finite (compact_over h c)).powerset.subset
    rintro _ ⟨y,t,rfl⟩
    exact values_over f H i t
  intro A D c
  by_cases b : A ⊆ H '' (E ∩ f.base ⁻¹' D)
  · have l := (s.finite (compact_over h c)).subset b
    have t := (w.inter (s.test (fun z => z ∉ A))).image a h (inter_subset_left.trans i)
    let G := fun z => f.base '' (S ∩ {x | H x = z})
    have u := On.finite_inter l G (fun z _ =>
      ((w.inter (s.level z)).image a h (inter_subset_left.trans i)) c)
    apply ((t c).compl.inter u).congr
    intro y _
    refine ⟨fun v => Set.Subset.antisymm ((values_subset f S H y A).mpr v.1)
      (fun z k => (values_mem f S H y z).mpr (v.2 z k)),?_⟩
    change values f S H y = A → _
    exact fun e => ⟨(values_subset f S H y A).mp (e.le),
      fun z k => (values_mem f S H y z).mp (e.ge k)⟩
  apply (On.empty Y D).congr
  intro y k
  change y ∈ (∅ : Set Y) ↔ values f S H y = A
  exact ⟨fun v => v.elim,fun e => (b ((e.ge).trans
    (values_over f H i k))).elim⟩
end Oka.Grauert.AnalyticSpace.Constructible
