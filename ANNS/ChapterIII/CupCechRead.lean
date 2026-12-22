module

public import ANNS.ChapterIII.CupVertexCover

/-! # ANNS III.2, (202)–(203). Reading a locally constant Čech cochain along a labelled diagram -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

variable {I : Type} {l : Y _⦋0⦌ → I} {B : I → Opens M}

open TopologicalComparison
variable {G : Type} [AddCommGroup G]

theorem origin_mem (p : ℕ) : (0 : ModelSpace p) ∈ simplex p := by simp [simplex]

namespace Diagram
variable {D : Diagram A Y}

theorem constant_on (c : D.Charted) (x : Y _⦋p⦌)
    (a : S (GX M G).obj U) (ha : Fits (D.param x) U)
    {y z : ModelSpace p} (hy : y ∈ simplex p) (hz : z ∈ simplex p) :
    a.val ⟨D.param x y,ha hy⟩ = a.val ⟨D.param x z,ha hz⟩ := by
  let f : simplex p → U := fun w => ⟨D.param x w,ha w.property⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp (D.continuous (s:=x) c)).subtype_mk _
  let : PreconnectedSpace (simplex p) := isPreconnected_iff_preconnectedSpace.mp (simplex_convex p).isPreconnected
  have h : IsLocallyConstant a.val := a.property
  exact (h.comp_continuous hf).apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨z,hz⟩

namespace Small
variable (d : D.Small B l)

def point (s : Y _⦋p⦌) : meet B (labels l s) :=
  ⟨D.param s 0,d.fits s (origin_mem p)⟩

def readCech (p : ℕ) (z : Comparison.A (GX M G) B p) : Cochain Y G p :=
  fun s => TopologicalComparison.eval G (d.point s) (z (labels l s))

theorem read_at (c : D.Charted) (z : Comparison.A (GX M G) B p)
    (s : Y _⦋p⦌) {y : ModelSpace p} (hy : y ∈ simplex p) :
    d.readCech p z s = (z (labels l s)).val ⟨D.param s y,d.fits s hy⟩ :=
  constant_on c s _ (d.fits s) (origin_mem p) hy

theorem cech_congr (z : Comparison.A (GX M G) B p) {s t : Fin (p+1) → I}
    (e : s = t) {x y : M} (hx : x ∈ meet B s) (hy : y ∈ meet B t) (he : x = y) :
    (z s).val ⟨x,hx⟩ = (z t).val ⟨y,hy⟩ := by
  cases e
  cases he
  rfl

theorem read_face (c : D.Charted) (z : Comparison.A (GX M G) B p)
    (s : Y _⦋p+1⦌) (i : Fin (p+2)) :
    d.readCech p z (Y.δ i s) =
      (z (labels l s ∘ i.succAbove)).val
        ⟨D.param s 0,meet_le B i.succAbove _ (d.fits s (origin_mem _))⟩ := by
  have h : Fits (D.param s) (meet B (labels l s ∘ i.succAbove)) :=
    fun _ hx => meet_le B i.succAbove _ (d.fits s hx)
  refine Eq.trans ?_ (constant_on c s _ h (face_mem p i (origin_mem p)) (origin_mem _))
  rw [d.read_at c z _ (origin_mem p)]
  exact cech_congr z (labels_face s i) _ _ (D.faces s i (origin_mem p))

theorem read_d (c : D.Charted) (z : Comparison.A (GX M G) B p) :
    d.readCech (p+1) (Comparison.d (GX M G) B p z) =
      differential Y G p (d.readCech p z) := by
  funext s
  rw [differential_apply,readCech,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,d.read_face c]
  rfl


def readZ (c : D.Charted) (z : Comparison.A (GX M ℤ) B p)
    (hz : Comparison.d (GX M ℤ) B p z = 0) : Z Y ℤ p :=
  ⟨d.readCech p z,by
    change differential Y ℤ p _ = 0
    rw [← d.read_d c,hz]
    rfl⟩

end Small
end Diagram

end ANNS.ChapterIII.IntersectionCup
