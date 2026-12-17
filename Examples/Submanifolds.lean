import ANNS.ChapterIII.Submanifolds

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open CategoryTheory Coherence Set

variable {S : Set X} (h : IsSubmanifold A S) (p : S)

example (hs : IsClosed S) (he : ∀ q : S, ∃ r, IndependentEquations A q r) :
    IsSubmanifold A S := definition_2_7.mpr ⟨hs,he⟩

example (a : Slice.Frame A p m n) :
    a.e '' (S ∩ a.e.source) = {z ∈ a.e.target | ∀ i : Fin n, z (Fin.natAdd m i) = 0} :=
  a.formula_141

example (a : Slice.Frame A p m n) : Spans (A.vanish S) a.generator := a.spans

example : h.atlas.Regular A Subtype.val := h.inclusion

example (k : h.atlas.Pure m) (l : A.Pure n) :
    letI := k.charted
    letI := l.charted
    Manifold.IsSmoothEmbedding 𝓘(ℝ,H m) 𝓘(ℝ,H n) ∞ (Subtype.val : S → X) :=
  h.smooth_embedding k l

include h in
example : Coherent (A.vanish S) := mini_exercise_2_8_i h

example : (TopCat.Sheaf.pullback CommRingCat (IsSubmanifold.j (S := S))).obj h.quotient ≅
    h.atlas.object.space.sheaf := mini_exercise_2_8_ii h

example : (A.object.space.presheaf.stalk p.val ⧸ h.stalkIdeal p) ≃+*
    h.atlas.object.space.presheaf.stalk p := h.stalkQuotient p

example : (A.oka.induced S).R ≅ h.atlas.scalarSheaf := h.inducedIso
