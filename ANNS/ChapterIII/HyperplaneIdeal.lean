module

public import ANNS.ChapterIII.CoordinateExponent
public import ANNS.ChapterIII.CoordinateIdeals
public import ANNS.ChapterIII.ParameterCentre

/-! # ANNS III.2.62. The chart comparison for an actual coordinate hyperplane on an arbitrary open domain -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

open Oka (HolGerm)
open Oka.HolGerm
open AnalyticGeometry.Euclidean

variable {p : D} {S : Set D} {j : Fin n}

theorem param_ideal (p : D) (j : Fin n)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ S ↔ y.val j = p.val j) (u : HolGerm (H n)) :
    u ∈ Oka.Third.ideal (ambient S) p.val ↔
      axis j ∣ linearEquiv (EuclideanSpace.equiv (Fin n) ℂ) u := by
  obtain ⟨f,hf,rfl⟩ := Oka.exists_germAt_representative u p.val
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let g (v : Hardy.W (Fin n)) := f (e v + p.val)
  have hg : AnalyticAt ℂ g 0 :=
    hf.comp_of_eq ((e.analyticAt 0).add analyticAt_const) (by simp)
  have hu : linearEquiv e (Oka.germAt f p.val hf) = ofFun g hg := rfl
  have hs : ∀ᶠ y in 𝓝 p.val, y ∈ ambient S ↔ y j = p.val j :=
    (eventually_ambient p).mpr (hS.mono fun y hy ↦ (image_mem y).trans hy)
  rw [Oka.Third.mem_ideal,hu,axis_divides]
  have h : (∀ᶠ z in 𝓝 p.val, z ∈ ambient S → f z = 0) ↔
      ∀ᶠ z in 𝓝 p.val, z j = p.val j → f z = 0 :=
    eventually_congr (hs.mono fun y hy ↦ by rw [hy])
  rw [h,Parametrization.eventually_center]
  have hm : Filter.map e (𝓝 0) = 𝓝 0 := by simpa using e.toHomeomorph.map_nhds_eq 0
  rw [← hm,eventually_map]
  simp only [Pi.add_apply,add_eq_right]
  rfl

theorem hyperplane_ideal (p : D) (j : Fin n)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ S ↔ y.val j = p.val j) :
    Ideal.map (VanishingOrder.euclidean (R := model D) (x := p) (center p)).toRingHom ((vanishing (model D) S).atPoint p) =
      Ideal.span {axis j} := by
  let e := linearEquiv (EuclideanSpace.equiv (Fin n) ℂ)
  change Ideal.map (e.toRingHom.comp (center p).toRingHom) _ = _
  rw [← Ideal.map_map,← germIdeal_eq,← ideal_map]
  have hc : Oka.Third.ideal (ambient S) p.val = Ideal.comap e.toRingHom (Ideal.span {axis j}) :=
    Ideal.ext fun v ↦ (param_ideal p j hS v).trans Ideal.mem_span_singleton.symm
  rw [hc,Ideal.map_comap_of_surjective e.toRingHom e.surjective]

open LocRingSpC

variable (i : model D ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]

def chart (p : D) : LocalRing R (i.val.base p) ≃+* HolGerm (Hardy.W (Fin n)) :=
  (openStalk i p).trans (VanishingOrder.euclidean (R := model D) (x := p) (center p))

theorem chart_ideal (p : D) (j : Fin n)
    (hA : ∀ᶠ y in 𝓝 p, i.val.base y ∈ A ↔ y.val j = p.val j) :
    Ideal.map (chart i p).toRingHom ((vanishing R A).atPoint (i.val.base p)) =
      Ideal.span {axis j} := by
  change Ideal.map ((VanishingOrder.euclidean (R := model D) (x := p) (center p)).toRingHom.comp
    (localMap i p)) _ = _
  rw [← Ideal.map_map,map_open]
  exact hyperplane_ideal p j hA

theorem chart_exponent (ha : Hypersurface R A) (hi : Components.Irreducible R A)
    (p : D) (j : Fin n) (hA : ∀ᶠ y in 𝓝 p, i.val.base y ∈ A ↔ y.val j = p.val j)
    {P : FormalMultilinearSeries ℂ (Hardy.W (Fin n)) ℂ} {f : Hardy.W (Fin n) → ℂ}
    (hP : HasFPowerSeriesAt f P 0) (he : chart i p (F.germ (i.val.base p)) = ofFun f hP.analyticAt) :
    exponent A F = normalOrder j (Hardy.coefficients P) :=
  coordinate_formula ha hi (hA.self_of_nhds.mpr rfl) _ (chart_ideal i p j hA) hP he

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
