module

public import ANNS.ChapterI.NativeOpenFlatMayerVietoris
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # I.8.53: connecting classes for actual nontrivial flat-bundle forms

Closed overlap forms admit actual local lifts; their derivatives glue to
a closed form on the union. The resulting class is mathlib's connecting
map, with the restriction-minus-restriction sign used in ANNS.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


def cycles (U : Opens M) (p : ℕ) : Submodule ℂ (Open.Space A U p) := (d c hc A U p).ker

instance (U : Opens M) (p : ℕ) : AddCommGroup (cycles c hc A U p) := (cycles c hc A U p).addCommGroup
instance (U : Opens M) (p : ℕ) : Module ℂ (cycles c hc A U p) := (cycles c hc A U p).module

def homologyClass (U : Opens M) (p : ℕ) (a : cycles c hc A U p) : (complex c hc A U).homology p :=
  ((complex c hc A U).homologyπ p).hom ((complex c hc A U).cyclesMk a.val (p+1)
    ((ComplexShape.up ℕ).next_eq' rfl) (by
    simp only [complex,CochainComplex.of_d]
    exact a.property))

variable (U V : Opens M)

theorem connecting_representatives (p : ℕ) (a : cycles c hc A (U ⊓ V) p) :
    ∃ (b : Open.Space A U p × Open.Space A V p) (z : cycles c hc A (U ⊔ V) (p+1)),
      Open.difference A U V p b=a.val ∧ Open.diagonal A U V (p+1) z.val=pairD c hc A U V p b := by
  obtain ⟨b,hb⟩ := Open.difference_surjective A U V p a.val
  have hd : Open.difference A U V (p+1) (pairD c hc A U V p b)=0 := by
    rw [← difference_d,hb]
    exact a.property
  have hr : pairD c hc A U V p b ∈ (Open.diagonal A U V (p+1)).range :=
    (Open.range_diagonal A U V (p+1)).symm ▸ hd
  obtain ⟨z,hz⟩ := hr
  have hdz : d c hc A (U ⊔ V) (p+1) z=0 := by
    apply Open.diagonal_injective A U V (p+2)
    rw [map_zero,← diagonal_d,hz]
    exact Prod.ext (d_square c hc A U p b.1) (d_square c hc A V p b.2)
  exact ⟨b,⟨z,hdz⟩,hb,hz⟩

theorem connecting_homologyClass (p : ℕ) (a : cycles c hc A (U ⊓ V) p)
    (b : Open.Space A U p × Open.Space A V p) (z : cycles c hc A (U ⊔ V) (p+1))
    (hb : Open.difference A U V p b=a.val) (hz : Open.diagonal A U V (p+1) z.val=pairD c hc A U V p b) :
    (connecting c hc A U V p).hom (homologyClass c hc A (U ⊓ V) p a)=
      homologyClass c hc A (U ⊔ V) (p+1) z := by
  have hx : (forget₂ (ModuleCat ℂ) Ab).map
      ((complex c hc A (U ⊓ V)).d p (p+1)) a.val=0 := by
    simp only [complex,CochainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex c hc A U V).g.f p) b=a.val := hb
  have hz' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex c hc A U V).f.f (p+1)) z.val=
        (forget₂ (ModuleCat ℂ) Ab).map ((pairComplex c hc A U V).d p (p+1)) b := by
    simp only [pairComplex,CochainComplex.of_d]
    exact hz
  exact (shortComplex_shortExact c hc A U V).δ_apply p (p+1) rfl a.val hx b hb' z.val hz'
    (p+2) ((ComplexShape.up ℕ).next_eq' rfl)

end ANNS.NativeOpenFlat
