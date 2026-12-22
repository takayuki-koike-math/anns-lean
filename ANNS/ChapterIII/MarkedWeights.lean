module

public import ANNS.ChapterIII.MarkedJetMaps
public import ANNS.ChapterIII.OrderProduct
public import ANNS.ChapterIII.PrincipalStalks

/-! # ANNS III.2.71–72. Scaling the mark and intersecting order loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open ANNS.ChapterIII.VanishingOrder SurfaceDescent
variable {A B : FiniteIdeal R} {K : Set R.space}

namespace FiniteIdeal

theorem locus_sup (A B : FiniteIdeal R) (n : ℕ) :
    locus (A ⊔ B).ideal n = locus A.ideal n ∩ locus B.ideal n := by
  ext x
  change (A ⊔ B).atPoint x ≤ _ ^ n ↔ A.atPoint x ≤ _ ^ n ∧ B.atPoint x ≤ _ ^ n
  rw [sup_at,sup_le_iff]

theorem root_order (h : IsComplexManifold R) (hd : 0 < d) (u : LocalRing R x)
    (hu : u ^ d ∈ maximalIdeal (LocalRing R x) ^ (n*d)) :
    u ∈ maximalIdeal (LocalRing R x) ^ n := by
  rw [← le_pointOrder,pointOrder_pow h,nsmul_eq_mul,Nat.cast_mul] at hu
  rw [← le_pointOrder]
  cases e : pointOrder u using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    rw [e,mul_comm (d : ℕ∞),← Nat.cast_mul,← Nat.cast_mul,Nat.cast_le] at hu
    exact Nat.cast_le.mpr (Nat.le_of_mul_le_mul_right hu hd)

theorem locus_pow (h : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ) (hd : 0 < d) :
    locus (A ^ d).ideal (n*d) = locus A.ideal n := by
  ext x
  change (A ^ d).atPoint x ≤ _ ^ (n*d) ↔ A.atPoint x ≤ _ ^ n
  rw [pow_at]
  refine ⟨fun g u hu => root_order h hd u (g (Ideal.pow_mem_pow hu _)),fun g => ?_⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono g _

def mix (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) := A ^ m ⊔ B ^ n

theorem locus_mix (h : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m) :
    locus (A.mix n B m).ideal (n*m) = locus A.ideal n ∩ locus B.ideal m := by
  rw [mix,locus_sup,locus_pow h A n hm,Nat.mul_comm n m,locus_pow h B m hn]

theorem pull_mix (A B : FiniteIdeal R) (n m : ℕ) (π : T ⟶ R) :
    (A.mix n B m).pull π = (A.pull π).mix n (B.pull π) m := by
  rw [mix,mix,pull_sup,pull_pow,pull_pow]

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
