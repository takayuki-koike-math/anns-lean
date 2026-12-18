module

public import ANNS.ChapterIII.Ruckert

/-! # ANNS III.2.39. Local analytic subsets and the order reversing correspondence -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

def Analytic (R : LocRingSpC) (x : R.space) (P : SetGerm R x) : Prop :=
  ∃ (U : Opens R.space), x ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections R.space U),
    setGerm R x (ZeroSet (R := R) s) = P

theorem set_le : setGerm R x A ≤ setGerm R x B ↔
    ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ B := Iff.rfl

theorem zero_analytic (h : IsComplexSpace R) (I : Ideal (LocalRing R x)) :
    Analytic R x (zeroGerm h I) := by
  obtain ⟨V,hv,m,s,_,he⟩ := (unique_zero_germ h I).exists.choose_spec
  exact ⟨V,hv,m,s,he⟩

theorem le_zero (h : IsComplexSpace R) (P : SetGerm R x) (I : Ideal (LocalRing R x)) :
    P ≤ zeroGerm h I ↔ I ≤ germIdeal R x P := by
  refine Filter.Germ.inductionOn P fun a ↦ ?_
  let A : Set R.space := {y | a y}
  change setGerm R x A ≤ _ ↔ _ ≤ germIdeal R x (setGerm R x A)
  obtain ⟨V,_,hv,n,s,rfl⟩ := generators h.noetherian I (show x ∈ (⊤ : Opens R.space) from trivial)
  rw [zeroGerm_eq,germIdeal_eq,set_le]
  constructor
  · intro he
    exact (vanish_equations s hv).trans (vanishing_le he)
  intro he
  have e (i : Fin n) := (vanishing_germ hv (s i)).mp
    (show germAt R hv (s i) ∈ (vanishing R A).atPoint x from
      he (Ideal.subset_span (Set.mem_range_self i)))
  filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr e] with y hy hy' ha
  exact ⟨hy,fun i ↦ hy' i hy ha⟩

theorem germ_antitone (x : R.space) : Antitone (germIdeal R x) := by
  intro A B
  refine Filter.Germ.inductionOn A fun a ↦ Filter.Germ.inductionOn B fun b ↦ ?_
  exact fun h ↦ vanishing_le (A := {y | b y}) (B := {y | a y}) h

theorem zero_antitone (h : IsComplexSpace R) (x : R.space) :
    Antitone (zeroGerm h (x := x)) :=
  fun _ _ hij ↦ (le_zero _ _ _).mpr ((theorem_2_37 h _).symm ▸ hij.trans Ideal.le_radical)

theorem germ_radical (P : SetGerm R x) : (germIdeal R x P).IsRadical :=
  Filter.Germ.inductionOn P fun a ↦ vanishing_radical R {y | a y} x

theorem zero_germ_inverse (h : IsComplexSpace R) (hP : Analytic R x P) :
    zeroGerm h (germIdeal R x P) = P := by
  refine le_antisymm ?_ ((le_zero _ _ _).mpr le_rfl)
  obtain ⟨V,hv,m,s,rfl⟩ := hP
  rw [← zeroGerm_eq h _ hv]
  exact zero_antitone h _ ((le_zero _ _ _).mp le_rfl)

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
