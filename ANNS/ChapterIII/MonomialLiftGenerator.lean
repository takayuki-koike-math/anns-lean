module

public import ANNS.ChapterIII.MonomialSliceBoundary

/-! # ANNS III.2.71–72. Lifting a reduced local equation with a prescribed residue. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}

theorem lift_principal (f : O →+* O') (hf : Function.Surjective f) (s : O')
    (a : J.IsPrincipal) (h : J ≠ ⊤) (v : HasOrder (Ideal.map f J) 1)
    (e : Ideal.map f J = Ideal.span {s}) :
    ∃ t, f t = s ∧ J = Ideal.span {t} := by
  obtain ⟨z,hz,rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp
    (e.ge (Ideal.mem_span_singleton_self s))
  have b : Ideal.span {z} ≤ J := Ideal.span_le.mpr (singleton_subset_iff.mpr hz)
  refine ⟨z,rfl,le_antisymm (same_linear ?_ a h b) b⟩
  constructor
  · rw [pow_one]
    exact b.trans (le_maximalIdeal h)
  intro u
  have w := Ideal.map_mono (f := f) u
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_pow,map_maximalIdeal_of_surjective f hf] at w
  exact v.sharp (e.le.trans w)

theorem lift_family {α : Type} {β : Type} (f : O →+* O') (hf : Function.Surjective f)
    (s : β → O') (l : α ↪ β) (a : α → Ideal O)
    (w : ∀ i, (a i).IsPrincipal) (h : ∀ i, a i ≠ ⊤)
    (v : ∀ i, HasOrder (Ideal.map f (a i)) 1)
    (e : ∀ i, Ideal.map f (a i) = Ideal.span {s (l i)}) :
    ∃ t : β → O, f ∘ t = s ∧ ∀ i, a i = Ideal.span {t (l i)} := by
  have u (j : β) : ∃ z, f z = s j ∧ ∀ i, l i = j → a i = Ideal.span {z} := by
    by_cases g : j ∈ range l
    · obtain ⟨i,rfl⟩ := g
      obtain ⟨z,hz,b⟩ := lift_principal f hf _ (w i) (h i) (v i) (e i)
      exact ⟨z,hz,fun k hk => (l.injective hk).symm ▸ b⟩
    obtain ⟨z,hz⟩ := hf (s j)
    exact ⟨z,hz,fun i hi => (g ⟨i,hi⟩).elim⟩
  choose t ht p using u
  exact ⟨t,funext ht,fun i => p _ i rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
