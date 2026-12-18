module

public import Oka.PrincipalPartsDominance

/-! Fibrewise sets of all numerical functions are locally finite in number, and their downward closures give a set-theoretic model of domination. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

def valuesOn (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) : Set (ℕ → ℕ) :=
  relativeLength f M '' (moduleSupport M ∩ Fiber f.base y)

def downward (S : Set (ℕ → ℕ)) := {b | ∃ c ∈ S, b ≤ c}

def lowerOn (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) := downward (valuesOn f M y)

theorem lower_iff (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) (b : ℕ → ℕ) :
    b ∈ lowerOn f M y ↔ ∃ x ∈ moduleSupport M, f.base x = y ∧ b ≤ relativeLength f M x :=
  ⟨fun ⟨_,⟨x,⟨t,e⟩,rfl⟩,l⟩ => ⟨x,t,e,l⟩,
    fun ⟨x,t,e,l⟩ => ⟨_,⟨x,⟨t,e⟩,rfl⟩,l⟩⟩

theorem dominated_iff (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y z : Y) :
    Dominated f M y z ↔ lowerOn f M y ⊆ lowerOn f M z := by
  refine ⟨fun h b t => ?_,fun i x u e =>
    (lower_iff _ _ _ _).mp (i ((lower_iff _ _ _ _).mpr ⟨x,u,e,le_rfl⟩))⟩
  obtain ⟨x,a,e,l⟩ := (lower_iff _ _ _ _).mp t
  obtain ⟨w,c,s,k⟩ := h x a e
  exact (lower_iff _ _ _ _).mpr ⟨w,c,s,l.trans k⟩

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem finite_values {D : Set Y} (c : IsCompact D) : (valuesOn f M '' D).Finite := by
  have l := (relative_profile f m).finite (compact_over h c)
  refine l.powerset.subset ?_
  rintro _ ⟨y,t,rfl⟩
  exact image_mono (fun x w => ⟨w.1,show f.base x ∈ D from (show f.base x = y from w.2).symm ▸ t⟩)

theorem finite_lower {D : Set Y} (c : IsCompact D) : (lowerOn f M '' D).Finite := by
  have l := (finite_values h m c).image downward
  rw [Set.image_image] at l
  exact l
end Oka.Grauert.AnalyticSpace.PrincipalParts
