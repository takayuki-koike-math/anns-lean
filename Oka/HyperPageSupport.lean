module

public import Oka.HyperSpectralPropagation
public import Oka.HyperProperDegree
public import Oka.ParameterCoherence

/-! Support of subquotients and of every term of a spectral sequence of sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} R))

theorem mono_support (g : M ⟶ N) [Mono g] : moduleSupport M ⊆ moduleSupport N := by
  apply support_le
  intro V i s
  apply Cech.inj (b := g) inferInstance V
  rw [map_zero]
  exact zero_off N i _

theorem homology_support (T : ShortComplex (SheafOfModules.{0} R)) :
    moduleSupport T.homology ⊆ moduleSupport T.X₂ :=
  (Parameter.epi_support _ T.homologyπ).trans (mono_support T.iCycles)

theorem page_support (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) :
    moduleSupport ((E.page r hr).X x) ⊆ moduleSupport ((E.page 2).X x) := by
  induction r using Int.inductionOn' (b := 2) with
  | zero => exact Set.Subset.rfl
  | succ r l ih =>
    rw [Locality.support_iso (E.iso r (r+1) x rfl l).symm]
    exact (homology_support ((E.page r l).sc x)).trans (ih l)
  | pred r l _ => omega

variable {E} {a n : ℤ} {A : SheafOfModules.{0} R} (c : Convergence E a n A)

theorem grade_support (q : ℤ) :
    moduleSupport (c.gr q) ⊆ moduleSupport ((E.page 2).X (n-q,q)) := by
  let r := max 2 (max (q-a+2) (n-q+1))
  rw [Locality.support_iso (c.stable r q (by omega) (by omega) (by omega)).symm]
  exact page_support E _ _ _

theorem stage_support (q : ℤ) : moduleSupport (c.obj q) ⊆ moduleSupport A := by
  have := c.mono q
  exact mono_support (c.emb q)

theorem grade_total (q : ℤ) : moduleSupport (c.gr q) ⊆ moduleSupport A := by
  have : Epi (c.out q) := (c.exact q).epi_g
  exact (Parameter.epi_support _ (c.out q)).trans (stage_support c _)
end Oka.Grauert.Hyper
