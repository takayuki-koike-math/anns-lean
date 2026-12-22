module

public import ANNS.ChapterIII.KodairaFiniteSupport
public import ANNS.ChapterIII.NadelIdealImage
public import ANNS.ChapterIII.FrameSections

/-! # ANNS III.2.136. Testing membership in the image through any local frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


variable (e : L.data.Frame T)

def readSection (k : U ≤ T) (v : sec L.sheaf U) (j : Fin r) : A.Ring U :=
  e.coord k v j

theorem read_res (k : U ≤ T) (i : V ≤ U) (v : sec L.sheaf U) (j : Fin r) :
    readSection L e (i.trans k) (resM i v) j = resR (X := A.object.space.toRingedSpace) (T := U) (D := V) i (readSection L e k v j) := rfl

def InIdeal (U : Opens X) (t : sec (J.tensorWith L.sheaf) U) : Prop :=
  ∀ (D : Opens X) (i : D ≤ U) (k : D ≤ T) (j : Fin r),
    readSection L e k (resM i (Nadel.contractHol J L.data U t)) j ∈ J.onOpen D

theorem ideal_on_tensor (k : U ≤ T) (t : sec (J.tensorWith L.sheaf) U) (j : Fin r) :
    readSection L e k (Nadel.contractHol J L.data U t) j ∈ J.onOpen U := by
  have ha (V : Opens X) (a b : sec (J.tensorWith L.sheaf) V)
      (h : InIdeal L J e V a) (h' : InIdeal L J e V b) : InIdeal L J e V (a+b) := by
    intro D i l j
    unfold readSection
    rw [map_add,res_add,map_add,Pi.add_apply]
    exact Ideal.add_mem _ (h D i l j) (h' D i l j)
  have hp (V : Opens X) (f : sec J.asModule V) (v : sec L.sheaf V) :
      InIdeal L J e V (pureTensor f v) := by
    intro D i l j
    have h : Nadel.contractHol J L.data V (pureTensor f v) = J.sectionScalar f • v :=
      J.multiply_pure L.sheaf f v
    rw [h,res_smul]
    let a : A.Ring D := resR i (J.sectionScalar f)
    change e.coord l (a • resM i v) j ∈ J.onOpen D
    rw [map_smul,Pi.smul_apply]
    exact Ideal.mul_mem_right _ _ (J.res_mem (homOfLE i) (s := J.sectionScalar f) f.property)
  have hr {V W : Opens X} (i : W ≤ V) (v : sec (J.tensorWith L.sheaf) V)
      (hv : InIdeal L J e V v) : InIdeal L J e W (resM i v) := by
    intro D j l m
    rw [Nadel.contract_res,res_comp]
    exact hv D (j.trans i) l m
  apply (J.onOpen_iff _).mpr
  intro x
  obtain ⟨D,i,hx,h⟩ := local_induction (M := J.asModule) (N := L.sheaf) (InIdeal L J e)
    ha hp hr t x.property
  apply (J.germ_mem_iff _ _).mpr
  refine ⟨D,homOfLE i,hx,?_⟩
  have h' := h D le_rfl (i.trans k) j
  rw [Nadel.contract_res,res_comp] at h'
  exact h'

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
