module

public import ANNS.ChapterIII.DolbeaultAtlas

/-! # ANNS III.2.115. Chart coordinates by formula (93) and reconstruction -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

variable (a : P.Display) (p q : ℕ)

def pack : P.Form a.base p q →ₗ[ℂ] Coeff a p q where
  toFun v i J K := readCoeff J K (v.val ⟨a,le_rfl⟩ i)
  map_add' v w := funext fun i ↦ funext fun J ↦ funext fun K ↦
    map_add (readCoeff J K) (v.val ⟨a,le_rfl⟩ i) (w.val ⟨a,le_rfl⟩ i)
  map_smul' c v := funext fun i ↦ funext fun J ↦ funext fun K ↦
    map_smul (readCoeff J K) c (v.val ⟨a,le_rfl⟩ i)

def column (f : Coeff a p q) : Column a.domain r :=
  fun i ↦ writeCoeffs (M := Scalar a.domain) (f i)

def unpack (f : Coeff a p q) : P.Form a.base p q :=
  ⟨(a.fromColumn (column a p q f)).val,(a.fromColumn _).property,
    fun b h ↦ b.transform_degree a h (v := column a p q f)
      (fun i ↦ write_mem (M := Scalar a.domain) (f i))⟩

theorem unpack_val (f : Coeff a p q) :
    (unpack a p q f).val ⟨a,le_rfl⟩ = column a p q f :=
  a.fromColumn_apply _

def frameCoeffs : P.Form a.base p q ≃ₗ[ℂ] Coeff a p q where
  __ := pack a p q
  invFun := unpack a p q
  left_inv v := by
    apply a.form_ext
    rw [unpack_val]
    funext i
    exact formula_93 (Form.degree v a le_rfl i)
  right_inv f := by
    funext i J K
    change readCoeff J K ((unpack a p q f).val ⟨a,le_rfl⟩ i) = _
    rw [unpack_val]
    exact Bidegree.read_write (M := Scalar a.domain) (f i) J K

def restrictTo : P.Form ⊤ p q →ₗ[ℂ] Coeff a p q :=
  (frameCoeffs a p q).toLinearMap.comp (P.restrictForm p q le_top)

theorem reconstruct (v : P.Form ⊤ p q) :
    (frameCoeffs a p q).symm (restrictTo a p q v) = P.restrictForm p q le_top v :=
  (frameCoeffs a p q).symm_apply_apply _

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
