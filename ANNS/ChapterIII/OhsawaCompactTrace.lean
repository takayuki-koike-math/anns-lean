module

public import ANNS.ChapterIII.OhsawaTraceExp

/-! # ANNS III.2.193(i). Uniform strict positivity of the prescribed Levi trace over any compact set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}

theorem exp_mono (d : A.RealCOn ∞ ψ univ) (p : 0 < t) (l : t ≤ q)
    (e : 0 < traceLevi g (expFn t ∘ ψ) x) :
    0 < traceLevi g (expFn q ∘ ψ) x := by
  rw [exp_pos_iff g d (p.trans_le l)]
  exact ((exp_pos_iff g d p x).mp e).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right l (firstTrace_nonneg g x ψ)) _)

theorem exp_compact (d : A.RealCOn ∞ ψ univ) (h : StationaryTrace g ψ) (k : IsCompact K) :
    ∃ t, ∀ x ∈ K, 0 < traceLevi g (expFn t ∘ ψ) x := by
  let V (r : ℝ) := {x : X | 0 < r ∧ 0 < traceLevi g (expFn r ∘ ψ) x}
  have a (r : ℝ) : IsOpen (V r) :=
    (isOpen_lt continuous_const (continuous_const (y:=r))).inter
      (isOpen_lt continuous_const (trace_continuous g (real_post d (exp_smooth r))))
  have bnd (x : X) (_ : x ∈ K) : x ∈ ⋃ r, V r := mem_iUnion.mpr (exp_cover g d h x)
  have inc : Monotone V :=
    fun _ _ l _ p => ⟨p.1.trans_le l,exp_mono g d p.1 l p.2⟩
  obtain ⟨t,s⟩ := k.elim_directed_cover V a bnd inc.directed_le
  exact ⟨t,fun _ hx => (s hx).2⟩

theorem positive_minimum {f : X → ℝ} (k : IsCompact K) (a : Continuous f)
    (p : ∀ x ∈ K, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,l⟩ := k.exists_isMinOn h a.continuousOn
  exact ⟨f x,p x hx,fun _ u => l u⟩

theorem compact_trace [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
    [NoncompactSpace X] (p : 1 ≤ n) (k : IsCompact K) :
    ∃ (f : X → ℝ) (c : ℝ), A.RealCOn ∞ f univ ∧ 0 < c ∧ ∀ x ∈ K, c ≤ traceLevi g f x := by
  obtain ⟨u,d,h⟩ := trace_immersion g p
  obtain ⟨t,v⟩ := exp_compact g d h k
  have s := real_post d (exp_smooth t)
  obtain ⟨c,q,l⟩ := positive_minimum k (trace_continuous g s) v
  exact ⟨_,c,s,q,l⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
