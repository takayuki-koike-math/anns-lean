module

public import ANNS.ChapterIII.KodairaTensorDisplay

/-! # ANNS III.2.136. The difference between product weights and a reference metric is scalar -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


variable (L M : HolBundle.Object A 1)
    (a a' : L.data.Display) (d d' : M.data.Display)


variable (h : L.data.Metric) (k : M.data.Metric)
    (r₀ : (HolBundle.Line.tensor L M).data.Metric)

def difference (x : X) :=
  h.weight a x + k.weight d x - r₀.weight (combined L M a d) x

theorem difference_eq (ha : x ∈ a.base) (hd : x ∈ d.base)
    (ha' : x ∈ a'.base) (hd' : x ∈ d'.base) :
    difference L M a' d' h k r₀ x = difference L M a d h k r₀ x := by
  unfold difference
  rw [h.weight_change a a' ha ha',k.weight_change d d' hd hd',
    r₀.weight_change (combined L M a d) (combined L M a' d') ⟨ha,hd⟩ ⟨ha',hd'⟩,
    combined_coefficient L M a a' d d' ha hd ha' hd',norm_mul,mul_pow,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Metric.coeff_ne a a' ha ha')))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Metric.coeff_ne d d' hd hd')))]
  ring

def correction (x : X) :=
  difference L M (L.data.displays_cover x).choose (M.data.displays_cover x).choose h k r₀ x

theorem correction_eq (ha : x ∈ a.base) (hd : x ∈ d.base) :
    correction L M h k r₀ x = difference L M a d h k r₀ x :=
  difference_eq L M a _ d _ h k r₀ ha hd (L.data.displays_cover x).choose_spec
    (M.data.displays_cover x).choose_spec
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
