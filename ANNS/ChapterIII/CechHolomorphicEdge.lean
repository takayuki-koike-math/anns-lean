module

public import ANNS.ChapterIII.DolbeaultFiniteNatural
public import ANNS.ChapterIII.CechCoherentEvaluation

/-! # ANNS III.2.161, (218). The holomorphic edge is continuous in each fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace DolbeaultTopology

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000


open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)
open FormTopology
variable {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

open Bidegree
open Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X} {W T : Opens X}

abbrev HolSec (F : Object A s) (W : Opens X) := Sec (R:=(OkaSpace.analytic h).R) F.sheaf W

local instance topologySec (F : Object A s) (W : Opens X) :
    TopologicalSpace (HolSec h F W) :=
  let _ := CoherentCech.models h F.coherent
  (SectionTopology.Cech.structures (X:=OkaSpace.analytic h) F.sheaf).topology W

local instance scalarSec (F : Object A s) (W : Opens X) :
    Module ℂ (HolSec h F W) := SectionTopology.complex (X:=OkaSpace.analytic h) F.sheaf W

def readSec (x : X) (d : F.V x →ₗ[ℂ] ℂ) (W : Opens X) (hx : x ∈ W) :
    HolSec h F W →+ ℂ where
  toFun s := d ((F.data.fromSheaf W s).val ⟨x,hx⟩)
  map_zero' := map_zero d
  map_add' _ _ := map_add d _ _

theorem readSec_smul (x : X) (d : F.V x →ₗ[ℂ] ℂ) (W : Opens X) (hx : x ∈ W)
    (f : Coeff (OkaSpace.analytic h).R W)
    (s : HolSec h F W) :
    readSec (F:=F) h x d W hx (f • s) = (OkaSpace.analytic h).A.ev ⟨x,hx⟩
      ((OkaSpace.analytic h).T.map W f) * readSec (F:=F) h x d W hx s := by
  let a : A.Ring W := f
  have eq := (ThickModel.value_eq (R:=A.object) (U:=W) ⟨x,hx⟩ a h).trans
    (Atlas.value (A:=A) a ⟨x,hx⟩)
  change d (a.val ⟨x,hx⟩ • (F.data.fromSheaf W s).val ⟨x,hx⟩) = _
  rw [map_smul,smul_eq_mul]
  exact congrArg (· * _) eq.symm

theorem readSec_continuous (x : X) (d : F.V x →ₗ[ℂ] ℂ) (hx : x ∈ W) :
    Continuous (readSec (F:=F) h x d W hx) := by
  let _ := CoherentCech.models h F.coherent
  exact SectionTopology.continuous_evaluation
    (SectionTopology.Cech.structures (X:=OkaSpace.analytic h) F.sheaf)
    x (readSec (F:=F) h x d) (readSec_smul (F:=F) h x d) (fun _ _ _ _ _ => rfl) hx

abbrev edge (C : E.data.Encoding F.data p) (W : Opens X) : HolSec h F W →ₗ[ℂ] E.data.Form W p 0 where
  toFun s := C.toForm W (F.data.fromSheaf W s)
  map_add' x y := map_add (C.toForm W) (F.data.fromSheaf W x) (F.data.fromSheaf W y)
  map_smul' z s := map_smul (C.toForm W) z (F.data.fromSheaf W s)

theorem edge_continuous (a : E.data.Display) (hx : x ∈ W) (ha : x ∈ a.base)
    (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ) :
    Continuous (fun s => d (Form.point (edge h C W s) a x i)) := by
  let _ := CoherentCech.models h F.coherent
  let l := d.comp ((LinearMap.proj i).comp (C.read a x))
  apply (readSec_continuous (F:=F) h x l hx).congr
  intro s
  exact congrArg d (C.toForm_apply (F.data.fromSheaf W s) a ha hx i).symm

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
