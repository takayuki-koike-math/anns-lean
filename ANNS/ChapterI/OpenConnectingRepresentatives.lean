module

public import ANNS.ChapterI.OpenMayerVietorisSequence
public import ANNS.ChapterI.OpenDeRhamCohomology
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # I.8.53: actual representatives of the ordinary connecting map

The lift and its glued derivative exist by the already proved smooth
partition and gluing results. The formula is for mathlib's connecting map
in the existing Mayer-Vietoris sequence, not a newly postulated map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

def homologyClass (p : ℕ) (a : cycles (F := F) U p) : (complex (F := F) U).homology p :=
  ((complex (F := F) U).homologyπ p).hom ((complex (F := F) U).cyclesMk a.val (p+1)
    ((ComplexShape.up ℕ).next_eq' rfl) (by
    simp only [complex,CochainComplex.of_d]
    exact a.property))

end ANNS.OpenDeRham

namespace ANNS.OpenFormRestriction
open OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (U V : Opens E)

theorem connecting_representatives (p : ℕ) (a : cycles (F := F) (U ⊓ V) p) :
    ∃ (b : Space (F := F) U p × Space (F := F) V p) (c : cycles (F := F) (U ⊔ V) (p+1)),
      difference U V p b=a.val ∧ diagonal U V (p+1) c.val=pairD U V p b := by
  obtain ⟨b,hb⟩ := difference_surjective U V p a.val
  have hd : difference U V (p+1) (pairD U V p b)=0 := by
    rw [← difference_d,hb]
    exact a.property
  have hr : pairD U V p b ∈ (diagonal (F := F) U V (p+1)).range :=
    (range_diagonal (F := F) U V (p+1)).symm ▸ hd
  obtain ⟨c,hc⟩ := hr
  have hdc : d (U ⊔ V) (p+1) c=0 := by
    apply diagonal_injective U V (p+2)
    rw [map_zero,← diagonal_d,hc]
    exact Prod.ext (OpenEuclideanForms.d_square U b.1) (OpenEuclideanForms.d_square V b.2)
  exact ⟨b,⟨c,hdc⟩,hb,hc⟩

theorem connecting_homologyClass (p : ℕ) (a : cycles (F := F) (U ⊓ V) p)
    (b : Space (F := F) U p × Space (F := F) V p)
    (c : cycles (F := F) (U ⊔ V) (p+1))
    (hb : difference U V p b=a.val) (hc : diagonal U V (p+1) c.val=pairD U V p b) :
    (connecting U V p).hom (homologyClass (U ⊓ V) p a)=homologyClass (U ⊔ V) (p+1) c := by
  have hx : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((complex (F := F) (U ⊓ V)).d p (p+1)) a.val=0 := by
    simp only [complex,CochainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((shortComplex (F := F) U V).g.f p) b=a.val := hb
  have hc' : (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
      ((shortComplex (F := F) U V).f.f (p+1)) c.val=
        (forget₂ (ModuleCat.{max u v} ℂ) Ab).map
          ((pairComplex (F := F) U V).d p (p+1)) b := by
    simp only [pairComplex,CochainComplex.of_d]
    exact hc
  exact (shortComplex_shortExact (F := F) U V).δ_apply p (p+1) rfl a.val hx b hb' c.val hc'
    (p+2) ((ComplexShape.up ℕ).next_eq' rfl)

end ANNS.OpenFormRestriction
