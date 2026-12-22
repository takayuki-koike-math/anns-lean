module

public import ANNS.ChapterIII.OkaSpaceAtlas
public import Oka.NormalizeWeakCoherence

/-! # ANNS III.2.167. The sheaf of weakly holomorphic functions on the original space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}

variable (h : IsComplexSpace R) (r : Reduced R)

abbrev modelFunctions := ReducedFunctions.functions h r
abbrev modelAtlas := ReducedFunctions.atlas h r

/-- Values live only on the open regular part. -/
abbrev locus := reg (modelFunctions h r)
abbrev domain (U : Opens R.space) := regularPart (modelFunctions h r) U
abbrev sections (U : Opens R.space) := weakSections (modelFunctions h r) U

theorem mem_sections (v : domain h r U → ℂ) :
    v ∈ sections h r U ↔ ∃ f : R.space → ℂ,
      (∀ p ∈ U, ∃ C : ℝ, ∀ᶠ q in 𝓝[locus h r] p,
        Hol (modelFunctions h r) q f ∧ ‖f q‖ ≤ C) ∧
      ∀ q : domain h r U, v q = f q.val := by
  exact exists_congr fun f ↦ and_congr
    (forall_congr' fun p ↦ forall_congr' fun _ ↦ weak_iff) Iff.rfl

abbrev rings : RingSheaf R.space := weakSheaf (modelAtlas h r)
abbrev sheaf : SheafOfModules.{0} (structureSheaf R) := weakModule (modelAtlas h r)
abbrev inclusionMap : structureSheaf R ⟶ rings h r := inclusion (modelAtlas h r)

theorem smul_apply (a : Sections R.space U) (v : Sec (sheaf h r) U) (q : domain h r U) :
    (show sections h r U from a • v).val q =
      R.value (U := U) ⟨q.val,q.property.1⟩ a * (show sections h r U from v).val q :=
  weak_action (modelAtlas h r) a v q

/-- The original ANNS notion of coherence on the original ringed space. -/
theorem coherent : Coherent (sheaf h r) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact (coherent_iff_oka _).mpr (weak_coherent (modelAtlas h r))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization
