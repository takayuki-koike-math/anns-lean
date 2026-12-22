module

public import ANNS.ChapterIII.CupOrdinaryChern
public import ANNS.ChapterIII.SerreCompactFiniteness
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS III.2, (202)–(203). Intersections on the Picard group, without metric choices. -/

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

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

variable [T2Space M] [CompactSpace M] (b : A.Pure n) (ht : Triangulable A (2*n))
open ChernData

theorem space (A : Atlas M) : IsComplexSpace A.object := by
  let := Serre.compact_countable A
  exact example_2_31_i A.manifold

def equipped (A : Atlas M) (L : Picard.Classes A.object) : Factor A :=
  let P := Quotient.out (s:=HolBundle.isomorphisms A 1) ((Line.picard A).symm L)
  ⟨P,P.data.metric_exists.some⟩

theorem equipped_class (A : Atlas M) (L : Picard.Classes A.object) :
    Line.cl (equipped A L).obj = L := by
  rw [← Line.picard_apply]
  exact (congrArg (Line.picard A)
    (Quotient.out_eq (s:=HolBundle.isomorphisms A 1) ((Line.picard A).symm L))).trans
    ((Line.picard A).apply_symm_apply L)

def picNumber (b : A.Pure n) (ht : Triangulable A (2*n))
    (L : Fin n → Picard.Classes A.object) : ℤ :=
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  number (Tangent.Hermitian.choose b) ht (equipped A ∘ L)

theorem picNumber_perm (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    picNumber b ht (L ∘ σ) = picNumber b ht L := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact number_perm (Tangent.Hermitian.choose b) ht (equipped A ∘ L) σ

theorem picNumber_add (L : Fin n → Picard.Classes A.object) (i : Fin n)
    (u v : Picard.Classes A.object) :
    picNumber b ht (update L i (u+v)) =
      picNumber b ht (update L i u) + picNumber b ht (update L i v) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  simp only [picNumber,comp_update]
  exact number_add (Tangent.Hermitian.choose b) ht (equipped A ∘ L) i
    (cl_add (space A) (equipped A u) (equipped A v) (equipped A (u+v)) (by simp only [equipped_class]))

/-- The symmetric integral intersection form on the Picard group. -/
def pairing (b : A.Pure n) (ht : Triangulable A (2*n)) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin n => Picard.Classes A.object) ℤ :=
  MultilinearMap.mk' (picNumber b ht) (picNumber_add b ht) fun L i z u =>
    map_zsmul (AddMonoidHom.mk' (fun v => picNumber b ht (update L i v))
      (picNumber_add b ht L i)) z u

theorem pairing_perm (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    pairing b ht (L ∘ σ) = pairing b ht L :=
  picNumber_perm b ht L σ


end ANNS.ChapterIII.IntersectionCup
