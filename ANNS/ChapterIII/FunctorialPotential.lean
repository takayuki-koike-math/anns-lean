module

public import ANNS.ChapterIII.GlobalPotentialPullback

/-! # ANNS III.2.100. Admissibility at the chosen centers and functoriality of the pullback -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

variable {P Q : Data B} {D : Opens Y}

theorem centers_iff (hF : A.Regular B F) (P : Data B) :
    Admissible F P ↔ ∀ x : X,x ∈ closure {z | P.function (F x) (F z) ≠ ⊥} := by
  refine ⟨fun h x ↦ (h.valid hF (F x)).dense (P.center _),?_⟩
  intro he p
  apply (valid_iff (comp_psh hF P p)).mp
  refine ⟨comp_psh hF P p,?_⟩
  intro x hx
  rw [_root_.mem_closure_iff]
  intro W ho hw
  let U := inverse hF (P.domain (F x))
  let V := inverse hF (P.domain p)
  have hx' : x ∈ U := P.center _
  obtain ⟨z,⟨hz,hp,hq⟩,hf⟩ := _root_.mem_closure_iff.mp (he x) _
    (ho.inter (U.isOpen.inter V.isOpen)) ⟨hw,hx',hx⟩
  exact ⟨z,hz,(P.compat (F x) p (F z) hp hq).finite_iff.mp hf⟩

theorem composition_iff (hF : A.Regular B F) (hG : B.Regular C G)
    (R : Data C) (hp : Admissible G R) :
    Admissible F (compose hG R hp) ↔ Admissible (G ∘ F) R := by
  rw [centers_iff hF,centers_iff (hG.comp hF)]
  rfl

theorem Pull.comp {T : Global C} {R : Global B} {S : Global A}
    (hg : Pull G T R) (hf : Pull F R S) : Pull (G ∘ F) T S := by
  obtain ⟨hG,P,hp,rfl,rfl⟩ := hg
  have hF := hf.choose
  have hq := hf.admissible rfl
  refine ⟨hG.comp hF,P,(composition_iff hF hG P hp).mp hq,rfl,?_⟩
  rw [hf.eq hF hq rfl]
  apply global_eq.mpr
  exact fun x ↦ SameAt.refl A x _

theorem compose_chart (hF : A.Regular B F) (hp : Admissible F P) (p : X)
    (ha : A.Admits a) {c : Chart Y} (hc : B.Admits c) (hi : U ≤ (compose hF P hp).domain p)
    (hs : MapsTo F U c.e.source) :
    PotentialCurrent.Pull (Chart.coord a c F)
      (localCurrent c (P.domain (F p)) (P.function (F p)))
      (localCurrent a U ((compose hF P hp).function p)) :=
  pull_coords (P.valid (F p)) (((compose hF P hp).valid p).mono hi) hF ha hc hs
    (fun _ hx ↦ hi hx)

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
