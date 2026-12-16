module

public import ANNS.ChapterII.SingularOneLoop
public import ANNS.ChapterII.GoodDegreeDetection

/-! # ANNS II.3.81, II.3.85. Locally path connected spaces. Detection in degree one holds already on each cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


variable [LocallyPathConnectedSpace X]

omit [AddCommGroup G] in
theorem local_on_paths (V : Opens X) (v : X → G)
    (hv : ∀ {x y : X} (p : Path x y), Set.range p ⊆ V → v x = v y) :
    IsLocallyConstant (fun x : V ↦ v x.val) := by
  have : LocallyPathConnectedSpace V := V.isOpen.locallyPathConnectedSpace
  let g : ZerothHomotopy V → G := ZerothHomotopy.lift (fun x ↦ v x.val)
    (fun _ _ p ↦ hv (p.map continuous_subtypeVal) (by rintro _ ⟨t,rfl⟩; exact (p t).property))
  exact (IsLocallyConstant.of_discrete g).comp_continuous ZerothHomotopy.isQuotientMap_mk.continuous

theorem cover_injective (hu : iSup U = ⊤) (G : Type u) [AddCommGroup G] :
    Function.Injective (SingularEdge.toSingular hu G 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  have he : SingularEdge.toSingular hu G 1 (cl a ha) = singularClass (0 : SingularCycles X G) :=
    hz.trans (show singularClass (0 : SingularCycles X G) = 0 from
      (ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1).map_zero).symm
  obtain ⟨v,hv,hp⟩ := path_potentials hu a ha 0 he
  have hl (i : ι) : IsLocallyConstant (fun x : U i ↦ v i x.val) :=
    local_on_paths (U i) (v i) fun p h ↦ sub_eq_zero.mp (hp i p h).symm
  let b : A (GX X G) U 0 := fun t ↦ ⟨fun x ↦ v (t 0) x.val,(hl (t 0)).comp_continuous
    (show Continuous (fun x : meet U t ↦ (⟨x.val,x.property 0⟩ : U (t 0))) from
      continuous_subtypeVal.subtype_mk _)⟩
  refine (cl_zero_iff _ _).mpr ⟨b,?_⟩
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  let W := meet U ![i,j]
  have f : W ≤ U i := fun _ hx ↦ hx 0
  have g : W ≤ U j := fun _ hx ↦ hx 1
  apply Subtype.ext
  funext x
  exact (congrArg (eval G x) (OrderedCech.delta_zero (GX X G).obj U b i j f g)).trans
    ((hv i j x.val (f x.property) (g x.property)).trans (entry_eq a ![i,j] x))

theorem global_injective (G : Type u) [AddCommGroup G] :
    Function.Injective (SingularEdge.comparison X G 1) := by
  apply (injective_iff_map_eq_zero (SingularEdge.comparison X G 1)).mpr
  intro z hz
  obtain ⟨D,y,rfl⟩ := global_rep _ _ z
  rw [SingularEdge.comparison_leg] at hz
  rw [(cover_injective D.total G) (hz.trans (map_zero _).symm),map_zero]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
