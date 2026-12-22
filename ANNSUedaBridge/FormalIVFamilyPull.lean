module

public import ANNSUedaBridge.FormalIVGermInduction
public import ANNS.ChapterIII.ScalarGerm
public import ANNS.ChapterIII.PulledEquations

/-! # ANNS IV.2.14. Families and local representatives under a morphism -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open LocalCoordinates
variable {T : LocRingSpC} {D : Ideals T} {f : Family T} {L : Set T.space}

def transport (j : R ⟶ T) (f : Family T) : Family R :=
  fun y => localMap j y (f (j.val.base y))

def transfer (j : R ⟶ T) (D : Ideals T) : Ideals R :=
  fun y => Ideal.map (localMap j y) (D (j.val.base y))

theorem Regular.transport (j : R ⟶ T) (h : Regular f (j.val.base x)) :
    Regular (Frisch.transport j f) x := by
  obtain ⟨O,o,s,b⟩ := h
  refine ⟨(Opens.map j.val.base).obj O,o,j.val.c.app (op O) s,fun y hy => ?_⟩
  rw [Frisch.transport,b _ hy]
  exact PresheafedSpace.stalkMap_germ_apply j.val.toHom O y hy s

theorem Modulo.transport (j : R ⟶ T) (h : Modulo D f (j.val.base x)) :
    Modulo (transfer j D) (Frisch.transport j f) x := by
  obtain ⟨g,e,b⟩ := h
  refine ⟨_,e.transport j,?_⟩
  filter_upwards [(j.val.base.hom.continuous.tendsto x).eventually b] with y hy
  rw [Frisch.transport,Frisch.transport,← map_sub]
  exact Ideal.mem_map_of_mem _ hy

theorem FiniteNear.transfer (j : R ⟶ T) (d : FiniteNear D (j.val.base x)) :
    FiniteNear (Frisch.transfer j D) x := by
  obtain ⟨r,b,h,e⟩ := d
  refine ⟨r,fun i => transport j (b i),fun i => (h i).transport j,?_⟩
  filter_upwards [(j.val.base.hom.continuous.tendsto x).eventually e] with y hy
  rw [Frisch.transfer,hy,bundle,Ideal.map_span,← range_comp]
  rfl

end Frisch

end ANNS.ChapterIV.SteinLimit
