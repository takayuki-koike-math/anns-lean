module

public import ANNSUedaBridge.CompletedRestriction
public import ANNSUedaBridge.KernelGlue
public import ANNSUedaBridge.CountableMittagLeffler

/-! # ANNS IV.2.28. The discrepancy of two primitives is a global finite jet. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open scoped Line.GlobalJet
open Line.GlobalJet
variable (c : Cycle (completed C) T)

abbrev Vertices (C : Set X) {I : Type} (T : I → Opens C) (n : ℕ) :=
  ∀ i,(jets C n).group (T i)

def Primitive (n : ℕ) (b : Vertices C T n) : Prop :=
  ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
    (b i).val ⟨p,hi⟩ = (level c n).val i j p hi hj + (b j).val ⟨p,hj⟩

def lower (h : m ≤ n) (b : Vertices C T n) : Vertices C T m :=
  fun i => ⟨fun p => cut p.val h ((b i).val p),regular_cut h (b i).property⟩

theorem primitive_lower (h : m ≤ n) {b : Vertices C T n} (hb : Primitive c n b) :
    Primitive c m (lower h b) := by
  intro i j p hi hj
  change cut p h ((b i).val ⟨p,hi⟩) =
    (level c m).val i j p hi hj + cut p h ((b j).val ⟨p,hj⟩)
  rw [hb i j p hi hj,map_add,next_level]

/-- The defect between two local primitives is a global section, even if
there is no global lift of either primitive as an analytic cochain. -/
theorem global_gap {a b : Vertices C T n} (ha : Primitive c n a) (hb : Primitive c n b) :
    ∃ s : Space C n,∀ i p (hi : p ∈ T i),ev p n s = (a i).val ⟨p,hi⟩ - (b i).val ⟨p,hi⟩ := by
  have h : ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
      (a i - b i).val ⟨p,hi⟩ = (a j - b j).val ⟨p,hj⟩ := by
    intro i j p hi hj
    change (a i).val ⟨p,hi⟩ - (b i).val ⟨p,hi⟩ = (a j).val ⟨p,hj⟩ - (b j).val ⟨p,hj⟩
    rw [ha i j p hi hj,hb i j p hi hj,add_sub_add_left_eq_sub]
  obtain ⟨s,hs⟩ := Coeff.glue_top c.total (P := jets C n) (fun i => a i - b i) h
  exact ⟨⟨s.val,s.property⟩,hs⟩

def adjust (a : Vertices C T n) (s : Space C n) : Vertices C T n :=
  fun i => a i - (jets C n).resHom (homOfLE le_top) ⟨s.val,s.property⟩

theorem primitive_adjust {a : Vertices C T n} (ha : Primitive c n a) (s : Space C n) :
    Primitive c n (adjust a s) := by
  intro i j p hi hj
  change (a i).val ⟨p,hi⟩ - ev p n s =
    (level c n).val i j p hi hj + ((a j).val ⟨p,hj⟩ - ev p n s)
  rw [ha i j p hi hj,add_sub_assoc]

end JetSystem
end
end ANNS.ChapterIV.JetTopology
