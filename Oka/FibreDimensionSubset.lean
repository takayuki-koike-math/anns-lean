module

public import Oka.FibreDimensionClosed

/-! Source and target loci for the dimension of the fibres intersected with a closed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension

def onSet (f : X ⟶ Y) (E : Set X) (d : ℕ) : Set X :=
  {x ∈ E | d ≤ localDim X.A (E ∩ fibreSet f x) x}

theorem on_locus (P : ClosedIdeal X) (f : X ⟶ Y) (d : ℕ) :
    onSet f P.locus d = P.inclusion.base '' stratum (P.inclusion ≫ f) d := by
  ext x
  constructor
  · rintro ⟨h,l⟩
    let z : P.space := (⟨x,h⟩ : P.locus)
    exact ⟨z,show _ ≤ dimension _ z from l.trans (closed_map P f z).symm.le,rfl⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨z.property,le_trans h (closed_map P f z).le⟩

theorem onSet_analytic (f : X ⟶ Y) {E : Set X} (a : AnalyticSubset X.A E) (d : ℕ) :
    AnalyticSubset X.A (onSet f E d) := by
  rw [← equations_locus a,on_locus]
  exact remmert (equations a).inclusion.hol (equations a).space.atlas X.atlas (equations a).immersion.proper
    (analytic _ _)

def jumpOn (f : X ⟶ Y) (E : Set X) (d : ℕ) : Set Y :=
  f.base '' onSet f E d

theorem jumpOn_locus (P : ClosedIdeal X) (f : X ⟶ Y) (d : ℕ) :
    jumpOn f P.locus d = jump (P.inclusion ≫ f) d := by
  rw [jumpOn,on_locus,Set.image_image]
  rfl

theorem jumpOn_analytic (f : X ⟶ Y) {E : Set X} (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (d : ℕ) : AnalyticSubset Y.A (jumpOn f E d) := by
  rw [← equations_locus a] at h ⊢
  rw [jumpOn_locus]
  exact jump_analytic h d

theorem not_jumpOn (f : X ⟶ Y) {E : Set X} (a : AnalyticSubset X.A E) (y : Y) (d : ℕ) :
    y ∉ jumpOn f E (d+1) ↔ Bounded X.A (E ∩ Fiber f.base y) d := by
  rw [← equations_locus a,jumpOn_locus,not_jump]
  exact bounded_closed (equations a) (analytic_fibre f.hol Y.atlas y) _
end Oka.Grauert.AnalyticSpace.FibreDimension
