module

public import ANNS.ChapterIII.KodairaAllPowers
public import ANNS.ChapterIII.SerreCompactFiniteness
public import ANNS.ChapterIII.FubiniStudyMetric
public import ANNS.ChapterIII.ProjectiveLift

/-! # ANNS III.2.136. The vector space of sections and the linear evaluation maps -/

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


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

abbrev Global := L.data.HolSections ⊤

def hzero : Serre.Group A L.sheaf 0 ≃ₗ[ℂ] Global L := by
  let e := ((sheafCohomology_zero (TopCat.of X) (ring A.object.space.toRingedSpace) ⊤).app
    L.sheaf).toLinearEquiv
  refine { e.toAddEquiv.trans (L.data.fromSheaf ⊤) with map_smul' := ?_ }
  intro c t
  exact congrArg (L.data.fromSheaf ⊤) (e.map_smul (A.object.scalar c) t)

theorem finite_global [T2Space X] [CompactSpace X] : FiniteDimensional ℂ (Global L) := by
  let _ := (Serre.lemma_2_121_i (A:=A) L.data.finite_locally_free 0).1
  exact Module.Finite.equiv (hzero L)

def ev (x : X) : Global L →ₗ[ℂ] L.V x where
  toFun s := s.val ⟨x,trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalFrame (e : L.data.Frame T) (x : X) : Global L →ₗ[ℂ] ℂ :=
  (LinearMap.proj 0).comp ((e.read x).comp (ev L x))

theorem eval_section (e : L.data.Frame T) (s : sec L.sheaf ⊤) (x : X) :
    evalFrame L e x (L.data.fromSheaf ⊤ s) = inFrame L e s x := rfl

theorem eval_good (e : L.data.Frame T) (s : Global L) (hx : x ∈ T) :
    A.Good (fun z => evalFrame L e z s) x := by
  obtain ⟨t,rfl⟩ := (L.data.fromSheaf ⊤).surjective s
  exact inFrame_good L e hx t

theorem eval_zero_iff (e : L.data.Frame T) (hx : x ∈ T) (s : Global L) :
    evalFrame L e x s = 0 ↔ ev L x s = 0 := by
  change e.read x (ev L x s) 0 = 0 ↔ _
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero,Pi.zero_apply]⟩
  have he : e.read x (ev L x s) = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact h
  exact (e.write_read hx _).symm.trans ((congrArg (e.write x) he).trans (map_zero _))

theorem ev_surj (h : Interpolates L) (x : X) : Surjective (ev L x) := by
  obtain ⟨i,hi⟩ := L.data.cover x
  intro v
  let e := L.data.localFrame i
  obtain ⟨t,ht⟩ := value_surj h e hi (e.read x v 0)
  rw [value_eq] at ht
  have he : e.read x (sectionAt L t x) = e.read x v := funext fun j => by
    rw [Subsingleton.elim j 0];exact ht
  exact ⟨L.data.fromSheaf ⊤ t,(e.write_read hi _).symm.trans
    ((congrArg (e.write x) he).trans (e.write_read hi v))⟩

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
