module

public import ANNS.ChapterIII.LocalBlowSeries

/-! # ANNS III.2.71–72. Appending towers and inserting finite prefixes without introducing a limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1160000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
variable {H : Parallel.Family ι G}

variable {f : Q ⟶ N}

theorem Series.widen (a : Series π W n) (v : W ⊆ Z) :
    Nonempty (Series π Z n) := by
  induction a with
  | one t => exact ⟨.one (widenTower t v)⟩
  | cons t b ih => exact ⟨.cons (widenTower t v) (ih (preimage_mono v)).some⟩

/-- A finite prefix fits in the first tower. In particular, starting
with one specified stage does not increase the number of limits. -/
theorem Series.attach (a : Steps π W m) (b : Series ψ (π.val.base ⁻¹' W) n) :
    Nonempty (Series (ψ ≫ π) W n) := by
  cases b with
  | one u =>
    obtain ⟨t,_⟩ := Prefix.attach a u
    exact ⟨.one t⟩
  | @cons _ L P i j _ k u v =>
    obtain ⟨t,_⟩ := Prefix.attach a u
    rw [Category.assoc]
    exact ⟨.cons t v⟩

theorem Series.append (a : Series π W m) (b : Series ψ (π.val.base ⁻¹' W) n) :
    Nonempty (Series (ψ ≫ π) W (n+1+m)) := by
  induction a generalizing N with
  | one t => exact ⟨.cons t b⟩
  | @cons R G T π i W k t v ih =>
    rw [← Category.assoc]
    exact ⟨.cons t (ih b).some⟩

/-- A new tower followed by one fixed blowup, then the continuation. -/
theorem Series.after_stage (p : Tower π W) (s : Stage ψ X)
    (b : Series f ((ψ ≫ π).val.base ⁻¹' Z) n)
    (c : W ⊆ Z) (l : X ⊆ π.val.base ⁻¹' Z) :
    Nonempty (Series (f ≫ ψ ≫ π) Z (n+1)) := by
  rw [← Category.assoc]
  exact ⟨.cons (widenTower p c) (Series.attach (.single s l) b).some⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
