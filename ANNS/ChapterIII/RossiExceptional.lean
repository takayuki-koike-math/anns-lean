module

public import ANNS.ChapterIII.RossiPowers
public import Oka.IdealBaseGlobal
public import Oka.DiscreteAnalytic

/-! # ANNS III.2.188. Rossi's injectivity for a proper morphism to a Stein space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Rossi

open Set Filter Oka Oka.Grauert Oka.Transfer Oka.AnalyticSheaf Oka.Grauert.AnalyticSpace
open Oka.Stein Oka.Grauert.Serre Oka.Grauert.IdealFamily Oka.Grauert.StalkModule
open Oka.Grauert.ComplexStalk
open scoped Topology
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {f : X ⟶ Y} {E : Set Y}
variable {P : Ideals Y.R} {Q : Ideals X.R}

/-- Only finiteness on the support, off the designated finite set, is used. -/
theorem support_image (h : IsProperMap f.base) (m : Coherent X.R M)
    (b : ∀ y ∉ E, (moduleSupport M ∩ Fiber f.base y).Finite) {q : ℕ} (hq : 0 < q) :
    moduleSupport (Parameter.image f.lift M q) ⊆ E := by
  intro y hy
  by_contra t
  exact Exceptional.support f.lift q X.atlas Y.atlas (properSupport_of_proper h M) m hq hy (b y t)

/-- The ideal used here is the sheaf of germs vanishing on the inverse
    image as a set. No assumption that the extended ideal is radical is needed. -/
theorem injective (h : IsProperMap f.base) (s : IsStein Y.A) (m : Coherent X.R M)
    (e : E.Finite) (b : ∀ y ∉ E, (moduleSupport M ∩ Fiber f.base y).Finite)
    {q : ℕ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective (Sheaf.H.map (Canonical.mapAb
      (proj X.scalars (power X.T (Components.along X.T (f.base ⁻¹' E)) μ) M)) q) := by
  let P := Components.along Y.T E
  have l : Local P := IdealFamily.analytic Y.T Y.atlas (Y.atlas.analytic_finite e)
  have z : zeros P = E := zeros_along Y.T e.isClosed
  have i := support_image h m b hq
  obtain ⟨r, d⟩ := detected (properSupport_of_proper h M) m i e l z.ge s
  let J := pulled f.lift P
  have j : Local J := l.pulled f.lift
  have a : zeros J = f.base ⁻¹' E :=
    (zeros_pulled f.lift P X.atlas Y.atlas).trans (congrArg _ z)
  have k : IsCompact (zeros J) := a.symm ▸ h.isCompact_preimage e.isCompact
  obtain ⟨N, hN, w⟩ := uniform_power j k r
  refine ⟨N,hN,fun μ hμ => ?_⟩
  have u : power X.T (Components.along X.T (f.base ⁻¹' E)) μ ≤
      pulled f.lift (power Y.T P r) := by
    rw [← a, pulled_power]
    exact w μ hμ
  exact injective_of_le m.1 ((l.pow Y.T r).pulled f.lift) u (d r le_rfl)

end ANNS.ChapterIII.Rossi
