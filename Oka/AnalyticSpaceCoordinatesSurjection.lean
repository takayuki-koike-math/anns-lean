module

public import Oka.AnalyticSpaceCoordinatesMorphism
public import Oka.AnalyticSpaceReduction
public import Oka.JetTensorApproximation

/-! Lifting surjectivity through the nilradical using generators in the image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Coordinates
variable {W X Y Z : AnalyticSpace}

theorem surjective {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (π : S →+* T) (r : Function.Surjective (π.comp f))
    (m : RingHom.ker π ≤ Ideal.map f (RingHom.ker (π.comp f)))
    (n : ℕ) (h : RingHom.ker π ^ n ≤ (⊥ : Ideal S)) :
    Function.Surjective f := by
  let J := RingHom.ker (π.comp f)
  have l : J.map f ≤ RingHom.ker π := Ideal.map_le_iff_le_comap.mpr le_rfl
  have t : JetTensor.DenseFibre f f J := by
    intro s
    obtain ⟨a,ha⟩ := r (π s)
    exact ⟨a,m (by rw [RingHom.mem_ker,map_sub,show π (f a) = π s from ha,sub_self])⟩
  intro s
  obtain ⟨a,ha⟩ := JetTensor.approximate f f J t f (fun x => ⟨x,rfl⟩)
    (fun x => ⟨x,rfl⟩) n s
  rw [Ideal.map_pow] at ha
  exact ⟨a,(sub_eq_zero.mp (show s - f a = 0 from h ((Ideal.pow_right_mono l n) ha))).symm⟩

variable {x : X}

set_option maxHeartbeats 180000 in
theorem onto (f : X ⟶ Y) (r : Function.Surjective ((reduceMap f).stalkMap x))
    (m : RingHom.ker (reduce X.T x) ≤
      Ideal.map (f.stalkMap x) (RingHom.ker ((reduce X.T x).comp (f.stalkMap x)))) :
    Function.Surjective (f.stalkMap x) := by
  obtain ⟨n,h⟩ := reduction_nil X x
  let _ := StalkRing.ring (unthick X.A) x
  have z : Function.Surjective ((reduce X.T x).comp (f.stalkMap x)) := by
    intro s
    obtain ⟨u,hu⟩ := r s
    obtain ⟨v,hv⟩ := reduce_onto Y.T (f.base x) u
    exact ⟨v,(reduction_natural f x v).trans
      ((congrArg ((reduceMap f).stalkMap x) hv).trans hu)⟩
  exact surjective (R := Y.LocalRing (f.base x)) (S := X.LocalRing x)
    (T := Normalize.baseStalk X.A x) (f.stalkMap x) (reduce X.T x) z m n h
end Coordinates
end Oka.Grauert.AnalyticSpace
