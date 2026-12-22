module

public import ANNS.ChapterIII.CupChernDescent
public import ANNS.ChapterIII.ChernProductClass

/-! # ANNS III.2, (202)–(203). Integral representatives of the Picard classes of all factors -/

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

/-- Ordered Čech representatives, retaining the chosen transition logarithms. -/
structure ChernData (v : Factor A) where
  cover : v.obj.data.LogCover
  z : Comparison.A (GX M ℤ) cover.W 2
  closed : Comparison.d (GX M ℤ) cover.W 2 z = 0
  boundary : cm cover.W (incl M) 2 z = Comparison.d (scalars M) cover.W 1 cover.logs

namespace ChernData
variable {v : Factor A} (E : ChernData v)

abbrev Index := E.cover.I

section
variable [T2Space M] [ParacompactSpace M]

def Represents (E : ChernData v) : Prop :=
  kappa (GX M ℤ) 2 E.cover.total (cl E.z E.closed) = v.obj.data.c1

theorem exists_rep (v : Factor A) : ∃ E : ChernData v,E.Represents := by
  obtain ⟨C⟩ := v.obj.data.logarithms (X:=M)
  obtain ⟨z,hz,he,hc⟩ := C.c1_log
  exact ⟨⟨C,z,hz,he⟩,hc⟩

theorem picard (he : E.Represents) (h : IsComplexSpace A.object) :
    kappa (GX M ℤ) 2 E.cover.total (cl E.z E.closed) =
      Picard.c1 h (Line.cl v.obj) := by
  rw [Picard.Manifold.c1_eq v.obj h]
  exact he

theorem family (f : K → Factor A) :
    ∃ E : ∀ k,ChernData (f k),∀ k,(E k).Represents :=
  Classical.axiomOfChoice fun k => exists_rep (f k)

end

abbrev Indices (E : ∀ k,ChernData (f k)) := ∀ k,(E k).Index

variable [Finite K] (E : ∀ k,ChernData (f k))

def commonOpen (i : Indices E) : Opens M :=
  ⟨⋂ k,((E k).cover.W (i k) : Set M),isOpen_iInter_of_finite fun _ => (Opens.isOpen _)⟩

theorem common_le (i : Indices E) (k : K) : commonOpen E i ≤ (E k).cover.W (i k) :=
  iInter_subset _ k

theorem common_total : iSup (commonOpen E) = ⊤ := by
  apply top_unique
  intro x _
  have h (k : K) : ∃ i,x ∈ (E k).cover.W i := by
    have hx : x ∈ iSup (E k).cover.W := by rw [(E k).cover.total]; trivial
    exact Opens.mem_iSup.mp hx
  choose i hi using h
  exact Opens.mem_iSup.mpr ⟨i,mem_iInter.mpr hi⟩

end ChernData

end ANNS.ChapterIII.IntersectionCup
