module

public import ANNS.ChapterII.SingularOneClassification
public import ANNS.ChapterII.FlatExtensionGauge

/-! # ANNS II.3.85. Detection by a finite set of vectors, or on a locally connected base. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

variable {G F : Type} [CommGroup G] [MulAction G F]

open Filter Topology


/-- Pointwise discrete continuity detects the gauge on each open set. -/
def Detects (X : TopCat.{0}) (G F : Type) [CommGroup G] [MulAction G F] : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ g : U → G, (∀ v : F, IsLocallyConstant (fun u ↦ g u • v)) →
    IsLocallyConstant g

theorem detects_finite {ι : Type} [Finite ι] (v : ι → F)
    (hv : Function.Injective (fun g : G ↦ fun i ↦ g • v i)) : Detects X G F := by
  intro U _ g h
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact (eventually_all.mpr fun i ↦ (h (v i)).eventually_eq x).mono fun _ he ↦ hv (funext he)

theorem detects_orbit (v : F) (hv : Function.Injective (fun g : G ↦ g • v)) :
    Detects X G F :=
  detects_finite (fun _ : Unit ↦ v) fun _ _ h ↦ hv (congrFun h ())

theorem detects_regular : Detects X G G :=
  detects_orbit (1 : G) (by intro a b e; simpa using e)

theorem detects_line : Detects X ℂˣ ℂ :=
  detects_orbit (1 : ℂ) (by intro a b e; apply Units.ext; change (a : ℂ) * 1 = (b : ℂ) * 1 at e; simpa using e)

theorem detects_connected [LocallyConnectedSpace X] [FaithfulSMul G F] : Detects X G F := by
  intro U ho g h
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨V,⟨hV,hx,hc⟩,hvu⟩ :=
    (LocallyConnectedSpace.open_connected_basis x.val).mem_iff.mp (ho.mem_nhds x.property)
  filter_upwards [continuous_subtypeVal.continuousAt (hV.mem_nhds hx)] with y hy
  apply eq_of_smul_eq_smul (α := F)
  intro v
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hc.2
  have e : Continuous (fun t : V ↦ (⟨t.val,hvu t.property⟩ : U)) :=
    continuous_subtypeVal.subtype_mk _
  exact ((h v).comp_continuous e).apply_eq_of_preconnectedSpace ⟨y.val,hy⟩ ⟨x.val,hx⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [ContinuousSMul G F] [FaithfulSMul G F]

theorem isomorphic_iff_detected (hX : Detects X G F) (P Q : Presented X G F) :
    P.Isomorphic Q ↔ transition P = transition Q := by
  refine ⟨?_,isomorphic_of_equal P Q⟩
  rintro ⟨f,_,⟨D,hd⟩,ht⟩
  apply cech_eq_of_change P.flat Q.flat D (P.space.atlas.compatible_of_actsBy Q.space.atlas hd)
  exact fun a ↦ hX _ (D.opened a) _ fun v ↦ Extension.orbit_local P Q v f D hd ht a

end ANNS.ChapterII.Transition.FlatClass
