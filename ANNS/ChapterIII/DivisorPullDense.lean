module

public import ANNS.ChapterIII.DivisorFullPull

/-! # ANNS III.2.70. Every divisor pulls back from a complex space along a generically locally dominant manifold map -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

theorem not_zero_dense (h : IsComplexSpace R) (y : T.space)
    (hd : Dense {z | Function.Injective (sharp φ z)})
    {a : LocalRing R (φ.val.base y)} (ha : a ∈ (LocalRing R (φ.val.base y))⁰) :
    sharp φ y a ≠ 0 := by
  intro he
  obtain ⟨U,hu,s,hs,es⟩ := extends_coherent h.coherent _ ⟨a,ha⟩
  let b := read φ (le_refl (pre φ U)) s
  have hz : germAt T (show y ∈ pre φ U from hu) b =
      germAt T (show y ∈ pre φ U from hu) 0 := by
    unfold b
    rw [germ_read,show germAt R hu s = a from es,he,map_zero]
  obtain ⟨V,hv,i,j,e⟩ := T.space.presheaf.germ_eq y hu hu b 0 hz
  obtain ⟨z,hz,hj⟩ := hd.inter_open_nonempty V.carrier V.isOpen ⟨y,hv⟩
  have he' : germAt T (i.le hz) b = 0 := by
    rw [← LocalEquation.germ_cut i.le hz]
    exact (congrArg (germAt T hz) (e.trans (map_zero (T.space.presheaf.map j.op).hom))).trans
      (map_zero _)
  unfold b at he'
  rw [germ_read] at he'
  exact nonZeroDivisors.ne_zero (hs ⟨_,i.le hz⟩)
    ((show Function.Injective (sharp φ z) from hj) (he'.trans (map_zero _).symm))

theorem full_of_dense (h : IsComplexSpace R) (k : IsComplexManifold T)
    (hd : Dense {z | Function.Injective (sharp φ z)}) : Full φ := by
  intro y a ha
  let := ((corollary_2_5 k).2 y).2.1
  exact mem_nonZeroDivisors_of_ne_zero (not_zero_dense h y hd ha)

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
