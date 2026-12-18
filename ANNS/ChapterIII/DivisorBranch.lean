module

public import ANNS.ChapterIII.PrimeDimension

/-! # ANNS III.2.59. Branches of distinct prime divisors cannot coincide after an open immersion -/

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

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

def Over (Q : Component R) (P : Component T) : Prop :=
  Q.val ∈ components R (i.val.base ⁻¹' P.val)

theorem contains (h : IsComplexSpace R) (k : IsComplexSpace T)
    {Q : Component R} {P : Component T} (ho : Over i Q P) {E : Set T.space}
    (he : AnalyticSubset T E) (hs : Q.val ⊆ i.val.base ⁻¹' E) : P.val ⊆ E := by
  obtain ⟨x,hx⟩ := Component.nonempty Q
  obtain ⟨p,_,hp,eq⟩ := exclusive h (analytic_preimage P.property.1 i) ho hx
    (show univ ∈ 𝓝 x from univ_mem)
  apply P.property.2.1.identity k P.property.1 he
    (show i.val.base p ∈ P.val from ho.1.2.2 hp)
  apply Branches.set_le.mp
  rw [Branches.open_le i,eq,Branches.set_le]
  exact Eventually.of_forall fun _ hy ↦ hs hy

theorem over_unique (h : IsComplexSpace R) (k : IsComplexSpace T)
    {Q : Component R} {P L : Component T} (ho : Over i Q P) (hl : Over i Q L) : P = L := by
  apply Subtype.ext
  exact Set.Subset.antisymm (contains i h k ho L.property.1 hl.1.2.2)
    (contains i h k hl P.property.1 ho.1.2.2)

theorem over_cover (h : IsComplexSpace R) (hd : ConstantDim T) (P : Component T) :
    (⋃ Q : Component R, ⋃ (_ : Over i Q P), Q.val) = i.val.base ⁻¹' P.val := by
  ext x
  simp only [mem_iUnion,exists_prop]
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact hQ.1.2.2 hx
  intro hx
  obtain ⟨B,hB,hx⟩ := mem_sUnion.mp ((cover h (analytic_preimage P.property.1 i)).ge hx)
  exact ⟨⟨B,open_prime i h hd P hB⟩,hB,hx⟩

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem over_finite (h : IsComplexSpace R) (P : Component T) :
    LocallyFinite (fun Q : {Q : Component R // Over i Q P} ↦ Q.val.val) := by
  let f : {Q : Component R // Over i Q P} → components R (i.val.base ⁻¹' P.val) :=
    fun q ↦ ⟨q.val.val,q.property⟩
  exact (locally_finite h (analytic_preimage P.property.1 i)).comp_injective
    (g := f) fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun q : components R (i.val.base ⁻¹' P.val) ↦ q.val) he))

def coefficient (L : Divisor T) (Q : Component R) : ℤ :=
  if h : ∃ P : Component T, Over i Q P then L.val h.choose else 0

theorem coefficient_eq (h : IsComplexSpace R) (k : IsComplexSpace T) (L : Divisor T)
    {Q : Component R} {P : Component T} (ho : Over i Q P) : coefficient i L Q = L.val P := by
  have he : ∃ P, Over i Q P := ⟨P,ho⟩
  rw [coefficient,dite_eq_left he,over_unique i h k he.choose_spec ho]

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
