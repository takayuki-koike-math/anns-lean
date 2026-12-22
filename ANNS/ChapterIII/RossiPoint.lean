module

public import Oka.AnalyticSpaceAdicKernel
public import Oka.ExceptionalFibre
public import Oka.TraceRadicalGeometry
public import Oka.IdealFamilyPull
public import Oka.AnalyticSpaceReduced

/-! # ANNS III.2.188. Detection on the infinitesimal inverse images of finitely many points -/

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

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable {q : ℕ} (i : moduleSupport (Parameter.image f.lift M q) ⊆ E)
variable (e : E.Finite) (l : Local P) (z : E ⊆ zeros P)

include h m i e l z in
theorem at_point (p : E) :
    ∃ j : ℕ, ∀ r ≥ j, ∀ x : G Y.scalars ((AnalyticSpace.image f q).obj M) p.val,
      morph Y.scalars p.val ((AnalyticSpace.image f q).map
        (TraceTower.π f.lift X.scalars P M r)) x = 0 → x = 0 := by
  let L := (AnalyticSpace.image f q).obj M
  let _ := StalkRing.ring Y.T p.val
  let _ := structureAt Y.scalars L p.val
  have hd := Exceptional.finite_germ f.lift q Y.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) i (Leray.isolated_of e.isClosed e.isDiscrete) p.val
  have a := Exceptional.annihilation Y.scalars L p.val Y.T Y.atlas
    (grauert_on_support f.lift X.atlas Y.atlas h m q).1 hd
  let n := Module.finrank ℂ (G Y.scalars L p.val)
  obtain ⟨j, _, b⟩ := BaseChange.kernel_order h m p.val P l n
  refine ⟨j, fun r hr x hx => ?_⟩
  have w : P p.val ≤ StalkRing.maximal Y.T p.val :=
    (zeros_iff Y.T Y.atlas P p.val).mp (z p.property)
  change x ∈ (⊥ : Submodule (StalkRing.stalk Y.R p.val) (G Y.scalars L p.val))
  rw [← a]
  exact Submodule.smul_mono (Ideal.pow_right_mono w n)
    (le_refl (⊤ : Submodule (StalkRing.stalk Y.R p.val) (G Y.scalars L p.val))) (b r hr q x hx)

include h m i e l z in
theorem detected (s : IsStein Y.A) :
    ∃ j : ℕ, ∀ r ≥ j, Function.Injective
      (Sheaf.H.map (Canonical.mapAb (TraceTower.π f.lift X.scalars P M r)) q) := by
  let _ : Finite E := e
  obtain ⟨j, b⟩ := Exceptional.uniform (at_point h m i e l z)
  refine ⟨j, fun r hr => (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  apply (Exceptional.decomposition f.lift q Y.scalars X.atlas Y.atlas s h m i
    (Leray.isolated_of e.isClosed e.isDiscrete)).injective
  rw [map_zero]
  funext p
  rw [Exceptional.component]
  apply b r hr p
  exact (Exceptional.natural f.lift q Y.scalars (TraceTower.π f.lift X.scalars P M r)
    x p.val).trans (by rw [hx, map_zero])

end ANNS.ChapterIII.Rossi
