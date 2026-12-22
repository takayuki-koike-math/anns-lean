module

public import ANNS.ChapterIII.CurveTranslationDifferential

/-! # ANNS v1.2 p.517, III.2.178. Gluing dz as a specified global holomorphic frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


variable (c : X → OpenPartialHomeomorph X (H 1)) (hc : ∀ i, A.Admits ⟨1,c i⟩)
    (hm : ∀ i, i ∈ (c i).source)
    (he : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      ∃ z, c j ∘ (c i).symm =ᶠ[𝓝 (c i x)] fun w ↦ w + z)

/-- The basis at each point is literally dz for a chart over that point. -/
def globalFrame : (canonical b).data.Frame ⊤ where
  basis y := (CanonicalCoordinates.frame b (hc y.val)).basis ⟨y.val,hm y.val⟩
  sections j := by
    rw [Subsingleton.elim j 0]
    apply ((canonical b).data.section_iff _).mpr
    intro x _
    have h := (CanonicalCoordinates.frame b (hc x)).column_good (hm x) 0
    apply Atlas.RegularAt.congr h
    filter_upwards [(c x).open_source.eventually_mem (hm x)] with y hy
    have hv := equal_dz b (hc x) (hc y) hy (hm y) (he x y y hy (hm y))
    rw [(CanonicalCoordinates.frame b (hc x)).column hy,Presentation.extend,
      dite_eq_left (show y ∈ (⊤ : Opens X) from trivial)]
    rw [hv]

theorem globalFrame_value (i : X) {x : X} (hx : x ∈ (c i).source) :
    (globalFrame b c hc hm he).basis ⟨x,trivial⟩ 0 =
      (CanonicalCoordinates.frame b (hc i)).basis ⟨x,hx⟩ 0 :=
  equal_dz b (hc i) (hc x) hx (hm x) (he i x x hx (hm x))

def differential : Global (canonical b) :=
  ⟨_,(globalFrame b c hc hm he).sections 0⟩

theorem value (i : X) {x : X} (hx : x ∈ (c i).source) :
    ev (canonical b) x (differential b c hc hm he) =
      (CanonicalCoordinates.display b (hc i)).basisVector x 0 := by
  rw [Display.basisVector,(CanonicalCoordinates.display b (hc i)).frame.column hx]
  exact globalFrame_value b c hc hm he i hx

theorem coefficient (i : X) {x : X} (hx : x ∈ (c i).source) :
    evalFrame (canonical b) (CanonicalCoordinates.frame b (hc i)) x
      (differential b c hc hm he) = 1 := by
  change (CanonicalCoordinates.frame b (hc i)).read x
    (ev (canonical b) x (differential b c hc hm he)) 0 = _
  rw [value b c hc hm he i hx,Display.basisVector]
  exact (congrFun ((CanonicalCoordinates.frame b (hc i)).read_write hx (Pi.single 0 1)) 0).trans
    (Pi.single_eq_same _ _)

theorem nonzero (x : X) : ev (canonical b) x (differential b c hc hm he) ≠ 0 := by
  intro h
  have hv := (eval_zero_iff (canonical b) (CanonicalCoordinates.frame b (hc x))
    (hm x) (differential b c hc hm he)).mpr h
  exact one_ne_zero ((coefficient b c hc hm he x (hm x)).symm.trans hv)

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
