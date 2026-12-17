module

public import ANNS.ChapterIII.PositiveFundamental
public import ANNS.ChapterIII.RiemannianVolume
public import ANNS.ChapterIII.MatrixInertia

/-! # ANNS III.2.6. Global correspondence between metrics and real positive forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

/-- A smooth Hermitian metric in the point frames of the holomorphic tangent bundle. -/
def Metric (h : A.Pure n) := {a : X → Mat n // (∀ x, (a x).PosDef) ∧
  ∀ d : OpenPartialHomeomorph X (H n), A.Admits ⟨n,d⟩ →
    ∀ z ∈ d.target, Smooth (h.matrixIn a d) z}

/-- The underlying data are values in the exterior algebra, tested on real vectors. -/
def PositiveForm (h : A.Pure n) := {w : X → Alg n // (∀ x, Positive (w x)) ∧
  ∀ d : OpenPartialHomeomorph X (H n), A.Admits ⟨n,d⟩ →
    ∀ z ∈ d.target, SmoothExterior (h.exteriorIn w d) z}

variable {h}

theorem Metric.in_frame (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    (h.matrixIn a.val c z).PosDef :=
  (Sylvester.posDef_pull _ (h.toPoint_ne hc hz)).mpr (a.property.1 _)

theorem Metric.real (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    RealNear (h.matrixIn a.val c) z :=
  (c.open_target.eventually_mem hz).mono fun _ hw ↦ (a.in_frame hc hw).isHermitian

def Metric.form (a : Metric h) : PositiveForm h := by
  refine ⟨fundamental a.val,fun x ↦ (positive_iff _).mpr (a.property.1 x),?_⟩
  intro d hd y hy
  rw [h.exterior_fundamental]
  exact smooth_iff.mpr (a.property.2 d hd y hy)

theorem PositiveForm.frame_recover (w : PositiveForm h) (c : OpenPartialHomeomorph X (H n)) :
    h.exteriorIn w.val c =
      fun z ↦ ppForm singleRow (h.matrixIn (read ∘ w.val) c z) := by
  rw [← h.exterior_fundamental]
  exact congrArg (fun v ↦ h.exteriorIn v c) (funext fun x ↦ (w.property.1 x).recover.symm)

theorem PositiveForm.in_frame (w : PositiveForm h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    Positive (h.exteriorIn w.val c z) := by
  rw [w.frame_recover,positive_iff]
  exact (Sylvester.posDef_pull _ (h.toPoint_ne hc hz)).mpr (w.property.1 _).read_pos

def PositiveForm.metric (w : PositiveForm h) : Metric h := by
  refine ⟨read ∘ w.val,fun x ↦ (w.property.1 x).read_pos,?_⟩
  intro d hd y hy
  have hs := w.property.2 d hd y hy
  rw [w.frame_recover] at hs
  exact smooth_iff.mp hs

def remark_2_6 (h : A.Pure n) : Metric h ≃ PositiveForm h where
  toFun := Metric.form
  invFun := PositiveForm.metric
  left_inv a := Subtype.ext (funext fun x ↦ read_pp (a.val x))
  right_inv w := Subtype.ext (funext fun x ↦ (w.property.1 x).recover)

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
