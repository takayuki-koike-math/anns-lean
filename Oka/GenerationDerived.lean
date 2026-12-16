module

public import Oka.GenerationLift
public import Oka.SupportGermVanishing
public import Oka.DerivedSequence
public import Oka.NaturalZeroth

/-! Quotients supported off the exceptional locus have zero higher images. Removing such a quotient does not change any positive derived image. No coherence hypothesis is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type}

variable {p : Y} (hf : ProperSupport f M) (e : M ⟶ N) [Epi e]
variable (sep : Disjoint (moduleSupport N) (exceptional f (moduleSupport M)))
variable [T2Space X] [NormalSpace X] [T2Space Y] [LocallyCompactSpace Y]

abbrev kernelRow (v : M ⟶ N) := ShortComplex.mk (kernel.ι v) v (kernel.condition v)

omit [T2Space X] [NormalSpace X] in
theorem kernel_exact {v : M ⟶ N} [Epi v] : (kernelRow v).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel v) (inferInstanceAs (Mono (kernel.ι v)))
    (inferInstanceAs (Epi v))

omit [NormalSpace X] [T2Space Y] [LocallyCompactSpace Y] in
theorem finite_vanishing (h : ProperSupport f M)
    (k : ∀ p, (moduleSupport M ∩ Fiber f p).Finite) (q : ℕ) :
    IsZero (((direct σ).rightDerived (q+1)).obj M) := by
  let L := Relative.derived σ M (q+1)
  rw [IsZero.iff_id_eq_zero]
  ext W t
  change (t : Sec L W.unop) = 0
  choose U hu i he using fun p : W.unop =>
    Relative.supported_germs σ h (k p.val) q W.unop p.property t
  apply local_eq L i (fun x hx => ⟨⟨x,hx⟩,hu _⟩)
  intro p
  rw [he,rst_zero]

include hf e sep

omit [NormalSpace X] in
theorem higher_zero (q : ℕ) : IsZero (((direct σ).rightDerived (q+1)).obj N) :=
  finite_vanishing σ (hf.mono (Parameter.epi_support M e)) (finite hf e sep) q

theorem onto (q : ℕ) : Epi (((direct σ).rightDerived q).map e) := by
  cases q with
  | zero =>
    have := epi σ hf e sep
    have h : Epi ((zeroth σ M).inv ≫ ((direct σ).rightDerived 0).map e) := by
      rw [Canonical.zeroth_natural]
      infer_instance
    exact epi_of_epi (zeroth σ M).inv _
  | succ n => exact (higher_zero σ hf e sep n).epi _

theorem kernel_iso (q : ℕ) :
    IsIso (((direct σ).rightDerived (q+1)).map (kernel.ι e)) := by
  let L := Horseshoe.longExact (direct σ) (kernel_exact (v := e))
  have h : Epi (((direct σ).rightDerived (q+1)).map (kernel.ι e)) :=
    (L.middle (q+1)).exact.epi_f ((higher_zero σ hf e sep q).eq_of_tgt _ _)
  have k : Mono (((direct σ).rightDerived (q+1)).map (kernel.ι e)) :=
    (L.first q).exact.mono_g ((L.last q).exact.epi_f_iff.mp (onto σ hf e sep q))
  exact isIso_of_mono_of_epi _
end Oka.Grauert.Generation
