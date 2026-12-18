module

public import ANNS.ChapterIII.ManifoldQuotients
public import ANNS.ChapterIII.DoublePointGerm
public import Mathlib.Algebra.DualNumber

/-! # ANNS III.2.31(ii). The closed model cut out by any positive power of the coordinate -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

def power (k : ℕ) : DefiningIdeal line.object :=
  DefiningIdeal.generated (R := line.object) (fun _ : Fin 1 ↦ variableZ ⊤ ^ (k+1))

theorem coherent (k : ℕ) : (power k).IsCoherent :=
  DefiningIdeal.generated_coherent _ line.coherent

theorem complexSpace (k : ℕ) : IsComplexSpace (power k).object :=
  (power k).isComplexSpace line.manifold (coherent k).1

theorem support (k : ℕ) : (power k).support = ({0} : Set ℂ) := by
  apply Set.ext
  intro (z : ℂ)
  rw [power,DefiningIdeal.generated_support]
  have e : line.object.value (U := ⊤) ⟨z,trivial⟩ (variableZ ⊤ ^ (k+1)) = z ^ (k+1) :=
    Atlas.value (A := line) (W := ⊤) (variableZ ⊤ ^ (k+1)) ⟨z,trivial⟩
  exact ⟨fun h ↦ eq_zero_of_pow_eq_zero (e.symm.trans (h 0)),fun h _ ↦
    e.trans (by rw [show z = (0:ℂ) from h,zero_pow (Nat.succ_ne_zero _)])⟩

def origin (k : ℕ) : (power k).base := ⟨(0:ℂ),by rw [support]; exact mem_singleton _⟩

theorem unique (k : ℕ) (x : (power k).base) : x = origin k :=
  Subtype.ext (show x.val = (0:ℂ) from (show x.val ∈ ({0} : Set ℂ) by
    rw [← support k]; exact x.property))

theorem power_ideal (k : ℕ) :
    (power k).atPoint (0:ℂ) = Ideal.span {coordGerm ^ (k+1)} := by
  rw [power,DefiningIdeal.generated_germs,Set.range_const]
  exact congrArg (fun a ↦ Ideal.span {a})
    (map_pow (line.object.space.presheaf.germ ⊤ (0:ℂ) trivial).hom (variableZ ⊤) (k+1))

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
