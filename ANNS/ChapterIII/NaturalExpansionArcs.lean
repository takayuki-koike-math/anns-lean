module

public import ANNS.ChapterIII.NaturalExpansion

/-! # ANNS III.2.71–72. Every such expansion traces both parametrizations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}

variable {O : Opens ℂ} {j : ℕ} {w : ℂ} {r₀ : ℂ → ℂ}
variable {u : ∀ x, AnalyticAt ℂ φ x}

namespace Expansion
variable (l : Expansion u D O c j r₀) {z : (testSpace O c j).space}

theorem plus (e : coords z 1 = (coords z 0 - c)^(j+1)) :
    l.morphism.val.base z = ν u (coords z 0) := by
  apply point_inj
  rw [position,value,parametrization,curve,e,l.factorization _ (first_mem z)]

theorem minus (e : coords z 1 = - (coords z 0 - c)^(j+1)) :
    l.morphism.val.base z = ν u (-coords z 0) := by
  apply point_inj
  rw [position,value,parametrization,curve,e,neg_sq,neg_mul,l.factorization _ (first_mem z),neg_mul]

theorem inside (z : (testSpace O c j).space) :
    l.morphism.val.base z ∈ singular (surface φ) := by
  rcases side z with e|e
  · rw [l.plus e]; exact on_curve u _
  rw [l.minus e]; exact on_curve u _

theorem avoids : l.morphism.val.base ⁻¹' D ⊆ {mark l.center j} := by
  intro z hz
  apply mark_unique
  by_contra h
  have t := l.avoid _ (first_mem z) h
  change l.morphism.val.base z ∈ D at hz
  rcases side z with e|e
  · exact t.1 (l.plus e ▸ hz)
  exact t.2 (l.minus e ▸ hz)

theorem arcs : Arcs u c l.morphism (mark l.center j) := by
  have a : (1 : ℂ)^2 = 1 := by simp
  have b : (-1 : ℂ)^2 = 1 := by norm_num
  refine ⟨?_,⟨_,arc_tendsto l.center j a,?_⟩,⟨_,arc_tendsto l.center j b,?_⟩⟩
  · exact l.plus (z := mark l.center j) (by simp [mark_coords])
  · filter_upwards [O.isOpen.eventually_mem l.center] with w hw
    have h := arc_coords l.center j a hw
    have t := l.plus (z := arc l.center j a w) (by simp [h])
    rwa [h,pair₀] at t
  filter_upwards [O.isOpen.eventually_mem l.center] with w hw
  have h := arc_coords l.center j b hw
  have t := l.minus (z := arc l.center j b w) (by simp [h])
  rwa [h,pair₀] at t

theorem two_branches (a : φ 0 ≠ 0) (e : c ≠ 0) :
    ∃ B C, Both D l.morphism (mark l.center j) B C :=
  l.arcs.both a e l.inside ((dense_off l.center j).mono (compl_subset_compl.mpr l.avoids))

end Expansion

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
