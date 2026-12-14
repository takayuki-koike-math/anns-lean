module

public import ANNS.ChapterI.CompactPointCohomology
public import ANNS.ChapterI.CompactCylinderZeroCohomology

/-! # I.8.47: the compactly supported cohomology of the open cube

The Cartesian power is parenthesized recursively, starting with R^0.
Every cohomology group is the actual test-form quotient. Iterated fiber
integration identifies the top degree with the coefficient space; every
other degree vanishes. No dimension calculation is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactDeRham CompactCylinder

def Model : ℕ → Type
  | 0 => Fin 0 → ℝ
  | n+1 => ℝ × Model n

instance modelNormed : (n : ℕ) → NormedAddCommGroup (Model n)
  | 0 => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | n+1 => letI := modelNormed n; inferInstanceAs (NormedAddCommGroup (ℝ × Model n))

instance modelSpace : (n : ℕ) → NormedSpace ℝ (Model n)
  | 0 => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | n+1 => letI := modelSpace n; inferInstanceAs (NormedSpace ℝ (ℝ × Model n))

instance modelZeroSubsingleton : Subsingleton (Model 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → ℝ))

def domain : (n : ℕ) → Opens (Model n)
  | 0 => ⊤
  | n+1 => cylinder (domain n)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def topEquiv : (n : ℕ) → Cohomology (F := F) (domain n) n ≃ₗ[ℂ] F
  | 0 => CompactPoint.zeroEquiv (Model 0) F
  | n+1 => (cylinderEquiv (domain n) n).trans (topEquiv n)

theorem off_top_subsingleton : ∀ (n q : ℕ), q ≠ n →
    Subsingleton (Cohomology (F := F) (domain n) q)
  | 0,0,h => False.elim (h rfl)
  | 0,q+1,_ => CompactPoint.positive_subsingleton (Model 0) F q
  | n+1,0,_ => zero_cohomology_subsingleton (domain n)
  | n+1,q+1,h => by
    let : Subsingleton (Cohomology (F := F) (domain n) q) :=
      off_top_subsingleton n q (fun he ↦ h (congrArg Nat.succ he))
    exact ⟨fun a b ↦ (cylinderEquiv (domain n) q).injective (Subsingleton.elim _ _)⟩

theorem top_nontrivial [Nontrivial F] (n : ℕ) :
    Nontrivial (Cohomology (F := F) (domain n) n) :=
  (topEquiv F n).surjective.nontrivial

end ANNS.CompactCube
