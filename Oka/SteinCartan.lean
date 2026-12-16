module

public import Oka.ThickeningFunctions

/-! Stein embeddings and the Oka–Cartan theorems in all degrees.
In bounded embedding dimension a single proper embedding suffices. In general
we use a sequence of closed analytic embeddings on larger and larger opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}


/-- Every reduced space is included among the allowed thickenings. -/
def Functions.trivialThickening (A : Functions X) : Thickening A.R A where
  π := 𝟙 _
  comm := by
    intro U a b
    apply A.ext
    intro x
    rw [map_mul,map_mul,mul_comm]
  onto := fun a _ hp => ⟨_,le_rfl,hp,a,(ρ_id a).symm⟩
  finite := by
    intro p
    refine ⟨⊤,trivial,Empty,inferInstance,fun _ => 0,fun _ => rfl,?_⟩
    intro W i b hb x hx
    change b = 0 at hb
    exact ⟨W,le_rfl,hx,fun _ => 0,by rw [hb,map_zero]; simp⟩
  nil := by
    intro p
    refine ⟨⊤,trivial,1,?_⟩
    intro W i b hb
    change b = 0 at hb
    change ρ A.R i 1 * b = 0
    rw [hb,mul_zero]

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

omit [T2Space X] in
theorem IsStein.embed_compact (H : IsStein A) {K : Set X} (hk : IsCompact K) :
    ∃ P : Piece A, K ⊆ P.inner ∧ Topology.IsClosedEmbedding P.map ∧
      (∀ z ∈ P.D, Second.AnalyticSetAt P.Zset z) ∧
      ∀ x ∈ P.outer, ∃ U : Opens X, x ∈ U ∧ A.Coordinates P.s U := by
  obtain ⟨P,hP⟩ := H.piece hk
  exact ⟨P,hP,P.embedding,P.analytic,P.cover⟩

/-- In the bounded case all members of the exhaustion can be chosen using
the very same tuple of global functions. -/
theorem IsStein.embedding_exhaustion (H : IsStein A) :
    ∃ E : Tower A,
      (∀ n, Topology.IsClosedEmbedding (E.P n).map ∧
        ∀ z ∈ (E.P n).D, Second.AnalyticSetAt (E.P n).Zset z) ∧
      ((∃ d, EmbeddingDimensionLE A d) →
        ∃ (d : ℕ) (s : Fin (6*d+3) → A.Global) (hp : IsProperMap (A.tuple s))
          (hc : A.Coordinates s ⊤), E = embeddedTower hp hc) := by
  suffices h : ∃ E : Tower A, (∃ d, EmbeddingDimensionLE A d) →
      ∃ (d : ℕ) (s : Fin (6*d+3) → A.Global) (hp : IsProperMap (A.tuple s))
        (hc : A.Coordinates s ⊤), E = embeddedTower hp hc by
    obtain ⟨E,hE⟩ := h
    exact ⟨E,fun n => ⟨(E.P n).embedding,(E.P n).analytic⟩,hE⟩
  by_cases h : ∃ d, EmbeddingDimensionLE A d
  · obtain ⟨d,D⟩ := h
    obtain ⟨s,hp,_,hc⟩ := H.embedding (D.global H)
    exact ⟨embeddedTower hp hc,fun _ => ⟨d,s,hp,hc,rfl⟩⟩
  · obtain ⟨E⟩ := H.tower
    exact ⟨E,fun e => (h e).elim⟩

theorem IsStein.cartan_bounded (H : IsStein A) {d : ℕ} (hd : EmbeddingDimensionLE A d)
    {F : SheafOfModules.{0} A.R} (hF : Coherent A.R F) :
    Epi (F.freeHomEquiv.symm (id : F.sections → F.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj F).H q) :=
  H.cartan_via_embedding (hd.global H) hF

theorem IsStein.cartan (H : IsStein A)
    {F : SheafOfModules.{0} A.R} (hF : Coherent A.R F) :
    Epi (F.freeHomEquiv.symm (id : F.sections → F.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj F).H q) := by
  obtain ⟨E,_⟩ := H.embedding_exhaustion
  refine ⟨E.theoremA H hF,?_⟩
  rintro (_|n) hq
  · exact (lt_irrefl _ hq).elim
  · exact E.theoremB H hF n

theorem Thickening.cartan (D : Thickening R A) (H : IsStein A) (hM : Coherent R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  ⟨D.theoremA H hM,fun _ hq => D.theoremB H hM hq⟩

end Oka.Stein
