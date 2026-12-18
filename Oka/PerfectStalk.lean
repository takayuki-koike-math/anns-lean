module

public import Oka.PerfectColumns

/-! Specialize the two local matrices at an analytic point. The comparison is stated in the original stalk, with evaluation through its reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V : Opens Y} {p : Y}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (b : Atlas B)
variable (hc : (D.map ⊤).comp c = b.scalars)

def matrix (D : Thickening S B) (v : I → Row S J U) (h : p ∈ U) :=
  let _ := StalkRing.ring D p
  columns (R := stalk S p) (LocalRank.rows v h)

omit [Fintype J] in
theorem evaluation (v : I → Row S J U) (h : p ∈ U) :
    let _ := StalkRing.ring D p
    Evaluates (StalkRing.eval D p) (matrix D v h)
      (columns (LocalRank.evaluated D v ⟨p,h⟩).col) := by
  let _ := StalkRing.ring D p
  exact columns_evaluate (LocalRank.evaluate_row D v h)

include hc in
theorem stalk_formula (v : I → Row S J U) (w : J → Row S K U) (h : p ∈ U)
    {T : Type} [AddCommGroup T] [Module ℂ T] {q : ℕ} :
    let _ := StalkRing.ring D p
    ∀ {C : Cochains (stalk S p)},
      Presents C q (maximal D p) (matrix D v h) (matrix D w h) →
      Classes C q (StalkModule.constants c p) T →
      Module.finrank ℂ T + (LocalRank.evaluated D v ⟨p,h⟩).rank +
        (LocalRank.evaluated D w ⟨p,h⟩).rank = Fintype.card J := by
  let _ := StalkRing.ring D p
  dsimp only
  intro _ s m
  have e : (StalkRing.eval D p).comp (StalkModule.constants c p) = RingHom.id ℂ :=
    RingHom.ext (LocalRank.evaluate D c p b hc)
  rw [← rank,← rank (LocalRank.evaluated D w ⟨p,h⟩)]
  exact dimension e s (evaluation D v h) (evaluation D w h) m
end Oka.Grauert.Perfect
