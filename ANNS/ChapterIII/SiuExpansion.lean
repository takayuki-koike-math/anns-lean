module

public import ANNS.ChapterIII.ResidualLevels
public import ANNS.ChapterIII.ActiveSiuTerms

/-! # ANNS III.2.103. A decomposition stated without prescribed weights, countability, or choice of resolutions -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

abbrev Decomposition := (Component R → ℝ) × Current h a C K

/-- In (175) weights are extended by zero on the unused primes. The integration currents
in the sum are required only for nonzero coefficients. There is no prescribed indexing
of those primes and no hypothesis on the size of their set. -/
structure IsDecomposition (T : Current h a C K) (D : Decomposition h a C K) : Prop where
  nonnegative : ∀ P,0 ≤ D.1 P
  series : ∃ F : Family h a C K ((n-1)*2),OnSupport F D.1 ∧ WeakSum F D.1 (T - D.2)
  positive : Positive h a C K D.2
  residual : ∃ Z,Represents h a C K D.2 Z ∧ Residual h Z n


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

variable {D D' : Decomposition h a C K}

theorem IsDecomposition.weak (hd : IsDecomposition h a C K U₀ D) (hf : Terms h a C K F) :
    WeakSum F D.1 (U₀ - D.2) := by
  obtain ⟨G,hg,ht⟩ := hd.series
  exact ht.change_family hg fun P _ ↦ hf P

theorem IsDecomposition.active (hd : IsDecomposition h a C K U₀ D)
    (P : Function.support D.1) : 0 < D.1 P.val :=
  (hd.nonnegative P.val).lt_of_ne (Ne.symm P.property)

/-- The weak series in ANNS (175), indexed exactly once by each active prime. -/
theorem formula_175 (hd : IsDecomposition h a C K U₀ D) (hf : Terms h a C K F)
    (f : FormTest h a C K) :
    HasSum (fun P : Function.support D.1 ↦ (D.1 P.val : ℂ) * F.term P.val f)
      (U₀ f - D.2 f) :=
  formula_on_support (hd.weak hf) f

theorem IsDecomposition.coefficient (hd : IsDecomposition h a C K U₀ D)
    (hl : LocalPotentials h a C K) (hb : PrimeBound h a C K)
    (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    D.1 = divisorial h S := by
  obtain ⟨Z,hz,he⟩ := hd.residual
  funext P
  rw [weight_split hl hb hr hn hu hs hf hd.nonnegative hd.positive hz (hd.weak hf) P,
    he.zero a hn P,add_zero]

theorem IsDecomposition.unique (hd : IsDecomposition h a C K U₀ D)
    (hd' : IsDecomposition h a C K U₀ D')
    (hl : LocalPotentials h a C K) (hb : PrimeBound h a C K)
    (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    D = D' := by
  have he := (hd.coefficient hl hb hr hn hu hs hf).trans
    (hd'.coefficient hl hb hr hn hu hs hf).symm
  have hw := hd.weak hf
  rw [he] at hw
  exact Prod.ext he (sub_right_inj.mp (hw.unique (hd'.weak hf)))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
