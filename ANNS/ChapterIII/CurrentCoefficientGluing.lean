module

public import ANNS.ChapterIII.CurrentHorizontalKernel

/-! # ANNS III.2.114. Gluing of fixed bidegree currents on an arbitrary open subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent
open scoped Manifold

namespace Patching

variable {ι : Type} {W : ι → Opens (H n)} {K L : Set (H n)}
    {T : ∀ j,Current (W j)} {S : Current Ω}

open Positivity TensorProduct

theorem restrict_component (h : V ≤ Ω) (d : Alg n →ₗ[ℂ] ℂ) (S : Field (Current Ω) n) :
    component d (restrict h S) = restrictScalar h (component d S) :=
  component_map (restrictScalar h) d S

theorem restrict_coeff (h : V ≤ Ω) (J : Index p n) (K : Index q n)
    (S : Field (Current Ω) n) :
    readCoeff J K (restrict h S) = restrictScalar h (readCoeff J K S) :=
  restrict_component h ((exteriorBasis n).coord (code J K)) S

theorem field_ext (hw : ∀ j,W j ≤ Ω) (hc : (Ω : Set (H n)) ⊆ ⋃ j,(W j : Set (H n)))
    {u v : Field (Current Ω) n} (h : ∀ j,restrict (hw j) u = restrict (hw j) v) :
    u = v := by
  apply component_ext
  intro d
  apply restrict_ext hw hc
  intro j
  rw [← restrict_component,← restrict_component,h j]

theorem paste_field (hw : ∀ j,W j ≤ Ω) (hc : (Ω : Set (H n)) ⊆ ⋃ j,(W j : Set (H n)))
    (u : ∀ j,Field (Current (W j)) n) (ht : ∀ j,u j ∈ forms (Current (W j)) n p q)
    (hm : ∀ j k,restrict (inf_le_left (b := W k)) (u j) =
      restrict (inf_le_right (a := W j)) (u k)) :
    ∃ S ∈ forms (Current Ω) n p q,∀ j,restrict (hw j) S = u j := by
  have hs (J : Index p n) (K : Index q n) (j k) :
      restrictScalar (inf_le_left (b := W k)) (readCoeff J K (u j)) =
        restrictScalar (inf_le_right (a := W j)) (readCoeff J K (u k)) := by
    rw [← restrict_coeff,← restrict_coeff,hm j k]
  choose a ha using fun J K ↦ (paste_exists hw hc (T := fun j ↦ readCoeff J K (u j))
    (hs J K)).exists
  refine ⟨writeCoeffs a,write_mem _,fun j ↦ ?_⟩
  calc
    _ = writeCoeffs (fun J K ↦ readCoeff J K (u j) : Index p n → Index q n → _) := by
      simp only [writeCoeffs,Plurisubharmonic.PotentialCurrent.restrict,map_sum,map_tmul,LinearMap.id_apply,ha]
    _ = u j := formula_93 (ht j)

end Patching

end ANNS.ChapterIII.LocalDolbeault
