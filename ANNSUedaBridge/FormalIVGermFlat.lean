module

public import ANNSUedaBridge.FormalIVGerms
public import ANNSUedaBridge.FormalIVEquations

/-! # ANNS IV.2.14–15. Flat maps into and out of a ring of germs -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {κ : Type*} [Fintype κ]

theorem Generated.push {f : R →+* S} {a : κ → R} {x : κ → S}
    (h : Generated f a x) (p : S →+* T) :
    Generated (p.comp f) a (p ∘ x) := by
  obtain ⟨k,c,y,hc,rfl⟩ := h
  refine ⟨k,c,p ∘ y,hc,?_⟩
  funext i
  simp only [comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    RingHom.comp_apply,map_sum,map_mul]

theorem Generated.extend {p : R →+* S} {f : S →+* T} {a : κ → R} {x : κ → T}
    (h : Generated (f.comp p) a x) : Generated f (p ∘ a) x := by
  obtain ⟨k,c,y,hc,e⟩ := h
  refine ⟨k,fun j => p ∘ c j,y,fun j => ?_,e⟩
  rw [← row_natural,hc,map_zero]

namespace Neighborhoods.Germs
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable {A : ι → Type*} [∀ i, CommRing (A i)] {D : Neighborhoods A}
variable (G : D.Germs S)

/-- Flatness passes from the restrictions of a fixed compact neighbourhood
to the map from its ring to the common germ ring. -/
theorem to_germ (i : ι) (h : ∀ {j} (e : i ≤ j), (D.cut e).Flat) : (G.atPoint i).Flat := by
  apply flat_of_generates
  intro n a x hx
  obtain ⟨j,v,rfl⟩ := G.simultaneous x
  obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
  let w := D.cut hjk ∘ v
  have he : G.atPoint k ∘ w = G.atPoint j ∘ v := funext fun z => G.agree hjk (v z)
  have ha : G.atPoint k ∘ D.cut hik ∘ a = G.atPoint i ∘ a :=
    funext fun z => G.agree hik (a z)
  have e : G.atPoint k (row (D.cut hik ∘ a) w) = 0 := by
    rw [row_natural,he,ha,hx]
  obtain ⟨l,hkl,hl⟩ := G.vanish k _ e
  have hcomp : D.cut hkl ∘ D.cut hik ∘ a = D.cut (hik.trans hkl) ∘ a :=
    funext fun z => D.comp hik hkl (a z)
  rw [row_natural,hcomp] at hl
  have t := (flat_generates (h (hik.trans hkl)) (a := a) hl).push (G.atPoint l)
  have ep : (G.atPoint l).comp (D.cut (hik.trans hkl)) = G.atPoint i :=
    RingHom.ext fun z => G.agree (hik.trans hkl) z
  have ew : G.atPoint l ∘ D.cut hkl ∘ w = G.atPoint k ∘ w :=
    funext fun z => G.agree hkl (w z)
  rwa [ep,ew,he] at t

/-- Conversely a map out of the germ ring is flat if all its composites with
the maps from compact neighbourhoods are flat. -/
theorem from_germ (f : S →+* T) (h : ∀ i, (f.comp (G.atPoint i)).Flat) : f.Flat := by
  apply flat_of_generates
  intro n a x hx
  obtain ⟨i,v,rfl⟩ := G.simultaneous a
  exact (flat_generates (h i) (a := v) (x := x) hx).extend

end Neighborhoods.Germs

end ANNS.ChapterIV.SteinLimit
