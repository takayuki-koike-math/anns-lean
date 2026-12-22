module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Data.Fintype.Order

/-! # ANNS IV.2.14. Direct limit over shrinking compact neighbourhoods -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {ι : Type*} [Preorder ι]
variable {A : ι → Type*} [∀ i, CommRing (A i)] {S : Type*} [CommRing S]

/-- The order is by shrinking, so i ≤ j gives a restriction from i to j. -/
structure Neighborhoods (A : ι → Type*) [∀ i, CommRing (A i)] where
  cut : ∀ {i j : ι}, i ≤ j → A i →+* A j
  same : ∀ i x, cut (le_refl i) x = x
  comp : ∀ {i j k : ι} (h : i ≤ j) (g : j ≤ k) x, cut g (cut h x) = cut (h.trans g) x

namespace Neighborhoods
variable (D : Neighborhoods A)

def maps (i j : ι) (h : i ≤ j) : A i → A j := D.cut h

instance system : DirectedSystem A (fun {i j} h => D.maps i j h) where
  map_self {_} x := D.same _ x
  map_map {_ _ _} h g x := D.comp h g x

/-- A concrete germ ring, specified by representatives and the test for a zero germ. -/
structure Germs (S : Type*) [CommRing S] where
  atPoint : ∀ i, A i →+* S
  agree : ∀ {i j : ι} (h : i ≤ j) x, atPoint j (D.cut h x) = atPoint i x
  cover : ∀ x, ∃ i y, atPoint i y = x
  vanish : ∀ i y, atPoint i y = 0 → ∃ j, ∃ h : i ≤ j, D.cut h y = 0

namespace Germs
variable {D} (G : D.Germs S)

def map : Ring.DirectLimit A D.maps →+* S :=
  Ring.DirectLimit.lift A D.maps S G.atPoint (fun _ _ h => G.agree h)

theorem map_of (i : ι) (x : A i) : G.map (Ring.DirectLimit.of A D.maps i x) = G.atPoint i x :=
  Ring.DirectLimit.lift_of S G.atPoint (fun _ _ h => G.agree h) i x

theorem onto : Surjective G.map := by
  intro x
  obtain ⟨i,y,rfl⟩ := G.cover x
  exact ⟨_,G.map_of i y⟩

variable [IsDirectedOrder ι] [Nonempty ι]

theorem inj : Injective G.map := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨i,x,rfl⟩ := Ring.DirectLimit.exists_of z
  rw [G.map_of] at hz
  obtain ⟨j,h,e⟩ := G.vanish i x hz
  change D.maps i j h x = 0 at e
  rw [← Ring.DirectLimit.of_f h x,e,map_zero]

/-- The comparison with the actual ring direct limit, with its action on every representative. -/
def equiv : Ring.DirectLimit A D.maps ≃+* S :=
  RingEquiv.ofBijective G.map ⟨G.inj,G.onto⟩

theorem equiv_of (i : ι) (x : A i) :
    G.equiv (Ring.DirectLimit.of A D.maps i x) = G.atPoint i x :=
  G.map_of i x

/-- Represent an entire finite relation on one common compact neighbourhood.
No interchange of an infinite inverse limit with a stalk is involved. -/
theorem simultaneous {κ : Type*} [Finite κ] (z : κ → S) :
    ∃ i, ∃ v : κ → A i, G.atPoint i ∘ v = z := by
  choose j b h using fun k => G.cover (z k)
  obtain ⟨i,hi⟩ := Finite.bddAbove_range j
  have ge (k : κ) : j k ≤ i := hi (mem_range_self k)
  exact ⟨i,fun k => D.cut (ge k) (b k),funext fun k =>
    (G.agree (ge k) _).trans (h k)⟩

end Germs
end Neighborhoods

end ANNS.ChapterIV.SteinLimit
