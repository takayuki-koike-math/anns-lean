module

public import ANNS.ChapterIII.SurfaceBranchPull
public import ANNS.ChapterIII.CrossingAxes

/-! # ANNS III.2.71–72. Reading simple crossings in a centred surface chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}

/-- A centred coordinate description gives the original patch condition. -/
theorem normal_of_coord (c : Center M p 1) (s : Finset (Fin 2)) (hs : s.Nonempty)
    (he : ∀ᶠ z in 𝓝 p, z ∈ B ↔ ∃ i ∈ s, c.e z i = 0) :
    NormalAt M.object B p := by
  let b : ANNS.ChapterIII.ComplexGeometry.Chart X := ⟨2,c.e⟩
  let z : target b := ⟨c.e p,c.e.map_source c.mem⟩
  let j := Atlas.morphism (param_regular c.admitted)
  refine ⟨⟨2,target b,j,param_open c.admitted,z,c.e.left_inv c.mem⟩,s,hs,?_⟩
  have hj : ContinuousAt (fun u : target b => c.e.symm u.val) z :=
    (c.e.continuousAt_symm z.property).comp continuous_subtypeVal.continuousAt
  change ∀ᶠ u in 𝓝 z, c.e.symm u.val ∈ B ↔ ∃ i ∈ s, u.val i = c.e p i
  filter_upwards [hj.eventually (show ∀ᶠ w in 𝓝 (c.e.symm z.val), _
    by rw [show c.e.symm z.val = p from c.e.left_inv c.mem]; exact he)] with u hu
  change c.e.symm u.val ∈ B ↔ _ at hu
  rw [hu,c.e.right_inv u.property,c.zero]
  rfl

theorem axis_in_chart (c : Center M p 1) (i : Fin 2)
    (he : ∀ᶠ z in 𝓝 p, z ∈ B ↔ c.e z i = 0) : SmoothLocus.At M.object B p 1 := by
  let b : ANNS.ChapterIII.ComplexGeometry.Chart X := ⟨2,c.e⟩
  let z : target b := ⟨c.e p,c.e.map_source c.mem⟩
  let j := Atlas.morphism (param_regular c.admitted)
  have : LocallyRingedSpace.IsOpenImmersion j.val := param_open c.admitted
  let l := Euclidean.incl (target b)
  have hz : l.val.base z ∈ Node.axis i := by
    change c.e p i = 0
    rw [c.zero]
    rfl
  have hp := (SmoothLocus.open_iff (R := model (target b)) (x := z) l _).mp (axis_smooth i _ hz)
  have hj : ContinuousAt (fun u : target b => c.e.symm u.val) z :=
    (c.e.continuousAt_symm z.property).comp continuous_subtypeVal.continuousAt
  have eq : j.val.base ⁻¹' B =ᶠ[𝓝 z] l.val.base ⁻¹' Node.axis i := by
    filter_upwards [hj.eventually (show ∀ᶠ w in 𝓝 (c.e.symm z.val), _
      by rw [show c.e.symm z.val = p from c.e.left_inv c.mem]; exact he)] with u hu
    change c.e.symm u.val ∈ B ↔ u.val i = 0
    change c.e.symm u.val ∈ B ↔ _ at hu
    rw [hu,c.e.right_inv u.property]
  have hs := SmoothLocus.open_image (R := model (target b)) (x := z) j B
    ((SmoothLocus.congr (R := model (target b)) eq).mpr hp)
  rwa [show j.val.base z = p from c.e.left_inv c.mem] at hs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
