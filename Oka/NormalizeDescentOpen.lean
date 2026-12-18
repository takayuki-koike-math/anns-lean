module

public import Oka.NormalizeDescentUnit
public import Oka.OpenAtlas

/-! Descent of the ring sheaf over any open set of good points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

open Stein.Open Locality

theorem full_open (t : Function.Surjective j) (d : ∀ x ∈ U, DescendsAt u x) :
    SteinFactor.FullPull (onOpen B (pre j U)) (onOpen A U) (part j U) := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := t x.val
    exact ⟨⟨y,show j y ∈ U by rw [hy]; exact x.property⟩,Subtype.ext hy⟩
  intro Q s
  let i := (eq_pre U j Q).ge
  have ht : ∀ x ∈ up U Q, DescendsAt u x := by
    rintro _ ⟨y,_,rfl⟩
    exact d _ y.property
  obtain ⟨a,e⟩ := (sections_bijective t ht).surjective (ρ B.R i s)
  refine ⟨a,fun y => ?_⟩
  let z : pre j (up U Q) := ⟨y.val.val,(up_mem U (part j U y.val)).mpr y.property⟩
  exact (B.res i z s).symm.trans ((congrArg (B.ev z) e.symm).trans (u.ev a z))

theorem structure_open [T2Space X] [LocallyCompactSpace X]
    (t : Function.Surjective j) (c : IsProperMap j) (d : ∀ x ∈ U, DescendsAt u x) :
    IsIso (sub_map u U).ringMap := by
  let i := full_open t d
  exact iso_of_descends i.onto
    (descends_of_full (sub_map u U) (sub_proper c U).isClosedMap i)
end Oka.Grauert.Normalize
