module

public import Oka.ProjectiveFamilySpecialization
public import Oka.AnalyticSpaceSplitChangeMap

/-! The comparison for the marked family acts identically on the base, with square-zero coordinate the direct image comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
open AnalyticSpace
variable (b : Base) (D : Set Sphere) (hd : D.Finite)

variable {W Z : AnalyticSpace} {j : W ⟶ totalSpace} {g : W ⟶ Z} {k : Z ⟶ lineSpace}
variable (sq : IsPullback j g project k)

abbrev sourceMarked :=
  Split.middle (Split.back_coherent (marked b D hd) j) g (projection_stable sq).proper

abbrev targetMarked :=
  Split.space (X := Z) (Split.back_coherent (ideal_coherent b D hd) k)

abbrev markedComparison : sourceMarked b D hd sq ⟶ targetMarked (k := k) b D hd :=
  Split.compareDirect sq (marked b D hd) stein (projection_stable sq)

theorem comparison_base (z : Z) : (markedComparison b D hd sq).base z = z :=
  Split.compareDirect_base sq (marked b D hd) stein (projection_stable sq) z

theorem comparison_iff : IsIso (markedComparison b D hd sq) ↔
    IsIso (BaseChange.change sq 0 (J b D)) :=
  Split.compareDirect_iso sq (marked b D hd) stein (projection_stable sq)

theorem iso_away (he : D.Nonempty)
    (v : ∀ z, k.base z = b → 1 < D.ncard → BaseChange.FlatAt k z) :
    IsIso (markedComparison b D hd sq) := by
  apply (comparison_iff b D hd sq).mpr
  apply BaseChange.mixed sq (supported_J b D) (marked b D hd) 0
  intro z
  by_cases e : k.base z ≠ b ∨ D.ncard ≤ 1
  · exact Or.inr ⟨fun x _ => ideal_flat b D x,(ideal_good_iff b D hd he _).mpr e⟩
  push Not at e
  exact Or.inl (v z e.1 e.2)

abbrev fibreComparison (p : Base) :=
  markedComparison b D hd (FibreProduct.canonical project (atPoint p))

theorem fibre_iso (he : D.Nonempty) (p : Base) :
    IsIso (fibreComparison b D hd p) ↔ p ≠ b ∨ D.ncard ≤ 1 :=
  (comparison_iff b D hd _).trans (ideal_iso b D hd he p)

theorem fibre_failure (hn : 1 < D.ncard) : ¬ IsIso (fibreComparison b D hd b) := by
  have he : D.Nonempty := (Set.ncard_pos hd).mp (by omega)
  exact fun e => ((fibre_iso b D hd he b).mp e).elim (fun a => a rfl) (not_le.mpr hn)
end Oka.Grauert.ProjectiveFamily
