module

public import ANNS.ChapterIII.FiberLinePullback

/-! # ANNS III.2.205. The finite order isomorphism on the genuine sheaf of sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {m : ℕ}
variable {P u} (t : Trivializes P u m) (hm : 0 < m)
open Topology

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]
  [Module ℂ E] [Module ℂ F] [TopologicalSpace E] [TopologicalSpace F]

def ofEmbedding (f : E →ₗ[ℂ] F) (h : IsEmbedding f) (k : Surjective f) : E ≃L[ℂ] F := by
  let e := LinearEquiv.ofBijective f ⟨h.injective,k⟩
  refine ⟨e,h.continuous,h.continuous_iff.mpr ?_⟩
  exact continuous_id.congr fun x => (e.apply_symm_apply x).symm

theorem ofEmbedding_apply (f : E →ₗ[ℂ] F) (h : IsEmbedding f) (k : Surjective f) (x : E) :
    ofEmbedding f h k x = f x := rfl

end

variable [CompactSpace X] [ConnectedSpace X]

theorem Represents.surjective (p : Represents P a) (h : P.IsUnitaryFlat)
    (hm : 0 < m) (r : Radial A) (e : addOrderOf (line P) = m)
    (q : Normalized (adjust a u) m) :
    Surjective ((p.trivializes h q).pull hm r) := by
  intro s
  have d : addOrderOf (classOf (cover P) (adjust a u) (adjust_closed p.closed u)) = m := by
    rw [adjust_class (cover P) p.closed,p.order,e]
  obtain ⟨g,hg,hx⟩ := (p.family u h r s).factor r (cover P) (adjust_closed p.closed u) hm d q
  refine ⟨Kazama.element hg,ext P fun y => ?_⟩
  obtain ⟨j,hj⟩ := P.cover y.val.proj
  rw [Trivializes.pull_eval,Kazama.element_eval]
  change g (power P u m y) = _
  rw [p.trivializes h q j y hj,hx j _ hj _ ((p.mem u h r hj).mp y.property),insert_value P u s y hj]

def Represents.iso (p : Represents P a) (h : P.IsUnitaryFlat) (hm : 0 < m) (r : Radial A)
    (e : addOrderOf (line P) = m) (q : Normalized (adjust a u) m) :
    let _ := compactOpen P A
    Kazama.Space (powerImage A hm) ≃L[ℂ] Sections P A := by
  let _ := compactOpen P A
  exact ofEmbedding _ (p.embedding h r (p.trivializes h q) hm) (p.surjective h hm r e q)

theorem Represents.iso_apply (p : Represents P a) (h : P.IsUnitaryFlat)
    (hm : 0 < m) (r : Radial A) (e : addOrderOf (line P) = m)
    (q : Normalized (adjust a u) m) (g : Kazama.Space (powerImage A hm)) (y : domain P A) :
    let _ := compactOpen P A
    values P A (p.iso h hm r e q g) y = Kazama.values _ g ((p.trivializes h q).map hm r y) :=
  (p.trivializes h q).pull_eval hm r g y

end ANNS.ChapterIII.FiberExpansion.Line
