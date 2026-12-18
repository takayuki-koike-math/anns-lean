module

public import Oka.RelativeFlatnessEquations
public import Oka.AnalyticSpaceBaseFlatProducts
public import Oka.LocalBaseParameters
public import Oka.LocalBaseRestriction
public import Oka.FibreDimensionRestriction

/-! Regularity of the fibre and flatness of the ambient ring are invariant on passing to an open source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension IsLocalRing
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

theorem move_parameters {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (t : HasParameters R n) : HasParameters S n := by
  obtain ⟨l,a,b,c⟩ := t
  refine ⟨l.map e.toRingHom,by rw [List.length_map,a],?_,?_⟩
  · exact (LocalBase.transfer e.toRingHom e.toAddEquiv (fun t v => map_mul e t v) l).mp b
  · rw [← Ideal.map_ofList,c,map_maximalIdeal_of_surjective e.toRingHom e.surjective]

def open_slice (j : W ⟶ X) (h : OpenImmersion j) (f : X ⟶ Y) (w : W) :
    SliceRing f (j.base w) ≃+* SliceRing (j ≫ f) w := by
  let e := RingEquiv.ofBijective (j.stalkMap w) (h.stalk w)
  apply Ideal.quotientEquiv _ _ e
  rw [fibreCut,fibreCut,Ideal.map_map]
  have c : (j ≫ f).stalkMap w = (j.stalkMap w).comp (f.stalkMap (j.base w)) :=
    RingHom.ext (compose_at j f w)
  rw [c]
  rfl

theorem RegularAt.open_source {j : W ⟶ X} (h : OpenImmersion j)
    {w : W} (t : RegularAt f n (j.base w)) : RegularAt (j ≫ f) n w := by
  let _ := sliceLocal f (j.base w)
  let _ := sliceLocal (j ≫ f) w
  exact ⟨(BaseChange.open_flat h w).comp t.1,move_parameters (open_slice j h f w) t.2⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
