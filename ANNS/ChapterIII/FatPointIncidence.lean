module

public import ANNS.ChapterIII.FatPointInvertible
public import ANNS.ChapterIII.AxisStrictTrace
public import ANNS.ChapterIII.TranslatedPanel

/-! # ANNS III.2.74. The new exceptional curve meets the strict transform of the first exceptional curve normally. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace FatPoint

open PlaneCusp Panel PlanePair Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat nonZeroDivisors

attribute [local instance] Center.separated Center.countable

abbrev E₁ := Q.lift P.exc
abbrev E₂ := Q.exc
abbrev S : Set Q.up.object.space := Q.down.val.base ⁻¹' P.exc.val

theorem support : S = E₁.val ∪ E₂.val :=
  total_set Q.down P.exc.closed (singleton_subset_iff.mpr first_center)

theorem old (z : H 2) :
    (Q.first.loc z ∈ E₁.val ↔ z 1 = 0) ∧ Q.second.loc z ∉ E₁.val :=
  Q.lift_y (P := P.exc) (fun w ↦ P.second_exc w) z

theorem distinct : E₁ ≠ E₂ := by
  intro e
  have h : Q.second.loc 0 ∈ E₂.val := (Q.second_exc 0).mpr rfl
  rw [← e] at h
  exact (old 0).2 h

theorem meets (p : Q.center.space) :
    p ∈ E₁.val ∧ p ∈ E₂.val ↔ p = Q.first.origin := by
  constructor
  · rintro ⟨ha,hb⟩
    rcases Q.fiber hb with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact congrArg Q.first.loc (pair_ext ((Q.first_exc z).mp hb) ((old z).1.mp ha))
    exact ((old z).2 ha).elim
  rintro rfl
  exact ⟨(old 0).1.mpr rfl,(Q.first_exc _).mpr rfl⟩

theorem smooth : ∀ p ∈ E₁.val, SmoothLocus.At Q.up.object E₁.val p 1 := by
  apply Q.smooth_lift (P := P.exc) (smooth_exceptional P.center)
  intro p hp he
  obtain rfl := (meets p).mp ⟨hp,he⟩
  exact Q.first.smooth_axis 1 (G := E₁.val) (fun z ↦ (old z).1) 0 hp

theorem normal (p : Q.center.space) (hp : p ∈ S) : NormalAt Q.up.object S p := by
  by_cases he : p ∈ E₂.val
  · by_cases ho : p ∈ E₁.val
    · obtain rfl := (meets p).mp ⟨ho,he⟩
      apply Q.first.normal_in {0,1} ⟨0,Finset.mem_insert_self _ _⟩ (z := (0 : H 2))
      apply Eventually.of_forall
      intro w
      have hx : Q.first.loc w ∈ E₂.val ↔ w 0 = 0 := Q.first_exc w
      rw [support,mem_union,(old w).1,hx]
      simp only [Finset.mem_insert,Finset.mem_singleton,Pi.zero_apply]
      aesop
    rw [support]
    apply normal_congr _ (Q.exc_normal he)
    filter_upwards [E₁.closed.isOpen_compl.mem_nhds (show p ∈ E₁.valᶜ from ho)] with q hq
    exact (or_iff_right hq).symm
  exact normal_away Q.modification (B := P.exc.val) he (P.exc_normal hp)

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
