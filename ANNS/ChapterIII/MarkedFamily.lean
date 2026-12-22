module

public import ANNS.ChapterIII.MonomialSystemOne

/-! # ANNS III.2.71–72. Realizing a locally generated system of stalk ideals -/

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

abbrev System (R : LocRingSpC) := ∀ x : R.space, Ideal (LocalRing R x)

def Described (P : System R) (U : Opens R.space) (s : ι → Sections R.space U) : Prop :=
  ∀ (y : R.space) (hy : y ∈ U),
    P y = Ideal.span (Set.range fun i => germAt R hy (s i))

def Local (P : System R) : Prop :=
  ∀ x, ∃ U : Opens R.space, x ∈ U ∧ ∃ (m : ℕ) (s : Fin m → Sections R.space U),
    Described P U s

variable {P Q : System R} {s : ι → Sections R.space U}

theorem Described.cut (a : Described P U s) (i : V ≤ U) :
    Described P V (fun j => LocalEquation.cut i (s j)) := by
  intro y hy
  rw [a y (i hy)]
  exact congrArg (fun f : ι → LocalRing R y => Ideal.span (Set.range f))
    (funext fun j => (germAt_res (R := R) i hy (s j)).symm)

theorem Described.reindex (a : Described P U s) (e : σ ≃ ι) :
    Described P U (s ∘ e) := by
  intro y hy
  rw [a y hy]
  exact congrArg Ideal.span (e.surjective.range_comp
    (fun i => germAt R hy (s i))).symm

theorem Described.mem (a : Described P U s) (i : ι) :
    s i ∈ (conditions P).onOpen U :=
  fun y hy => (a y hy).ge (Ideal.subset_span (mem_range_self i))

theorem Described.stalk (a : Described P U s) (hx : x ∈ U) :
    (conditions P).atPoint x = P x := by
  refine le_antisymm (condition_le P x) ?_
  rw [a x hx]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (conditions P).germ_mem hx (a.mem i)

theorem Local.stalk (h : Local P) (x : R.space) : (conditions P).atPoint x = P x := by
  obtain ⟨_,hx,_,_,a⟩ := h x
  exact a.stalk hx

theorem Local.finite (h : Local P) : LocallyFinitelyGenerated (conditions P).asModule := by
  apply (conditions P).finite_iff.mpr
  intro x
  obtain ⟨U,hx,m,s,a⟩ := h x
  exact ⟨U,hx,m,s,fun y hy => (h.stalk y).trans (a y hy)⟩

theorem Local.coherent (h : Local P) (k : IsComplexSpace R) :
    (conditions P).IsCoherent := k.coherent.sub (conditions P).sub.ι h.finite

theorem local_iff : Local I.atPoint ↔ LocallyFinitelyGenerated I.asModule := I.finite_iff.symm

theorem realization (I : DefiningIdeal R) : conditions I.atPoint = I := by
  apply DefiningIdeal.ext_stalk
  intro x
  refine le_antisymm (condition_le _ x) ?_
  intro z hz
  obtain ⟨U,hx,s,hs,rfl⟩ := (I.mem_atPoint _).mp hz
  exact (conditions I.atPoint).germ_mem hx (fun y hy => I.germ_mem hy hs)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
