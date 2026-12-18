module

public import Oka.FibreDimensionMeagre
public import Oka.FibreDimensionOpen

/-! Meagreness of an image can be tested in source neighbourhoods. Restriction to open charts preserves fibre thresholds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
open scoped ENat
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

def MeagreAt {T : Type} [TopologicalSpace T] (g : X → T) (E : Set X) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, IsMeagre (g '' (U ∩ E))

variable {T : Type} [TopologicalSpace T] {g : X → T}

theorem MeagreAt.mono (h : MeagreAt g E x) (l : ∀ᶠ z in 𝓝 x, z ∈ F → z ∈ E) :
    MeagreAt g F x := by
  obtain ⟨U,u,b⟩ := h
  refine ⟨U ∩ {z | z ∈ F → z ∈ E},inter_mem u l,IsMeagre.mono (image_mono ?_) b⟩
  exact fun _ hz => ⟨hz.1.1,hz.1.2 hz.2⟩

theorem MeagreAt.union (h : MeagreAt g E x) (j : MeagreAt g F x) :
    MeagreAt g (E ∪ F) x := by
  obtain ⟨U,u,b⟩ := h
  obtain ⟨V,v,c⟩ := j
  refine ⟨U ∩ V,inter_mem u v,IsMeagre.mono ?_ (b.union c)⟩
  rintro _ ⟨z,⟨⟨l,k⟩,s|t⟩,rfl⟩
  · exact Or.inl ⟨z,⟨l,s⟩,rfl⟩
  exact Or.inr ⟨z,⟨k,t⟩,rfl⟩

theorem meagre_of_local (h : ∀ x, MeagreAt g E x) : IsMeagre (g '' E) := by
  choose U u b using h
  obtain ⟨S,c,s⟩ := countable_cover_nhds_of_sigmaCompact u
  refine IsMeagre.mono ?_ (isMeagre_biUnion c (fun x _ => b x))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,l,v⟩ := mem_iUnion₂.mp (show z ∈ ⋃ x ∈ S, U x by rw [s]; trivial)
  exact mem_iUnion₂.mpr ⟨x,l,z,⟨v,hz⟩,rfl⟩

theorem open_onSet (j : W ⟶ X) (h : OpenImmersion j) (f : X ⟶ Y)
    (a : AnalyticSubset X.A E) (q : ℕ) :
    onSet (j ≫ f) (j.base ⁻¹' E) q = j.base ⁻¹' onSet f E q := by
  ext w
  have d : AnalyticSubset X.A (fibreSet f (j.base w)) :=
    analytic_fibre f.hol Y.atlas (f.base (j.base w))
  change j.base w ∈ E ∧ (q : WithBot ℕ∞) ≤ localDim W.A
    (j.base ⁻¹' (E ∩ fibreSet f (j.base w))) w ↔ _
  rw [open_preimage j h (AnalyticSets.inter a d)]
  rfl

theorem jump_meagre_at (f : X ⟶ Y) (a : AnalyticSubset X.A E) (s : Fin m → Y.A.Global)
    (b : ∀ᶠ z in 𝓝 x, z ∈ E → localDim X.A E z < ↑(m+q)) :
    MeagreAt (Y.A.tuple s ∘ f.base) (onSet f E q) x := by
  obtain ⟨V,l,o,hx⟩ := mem_nhds_iff.mp b
  let U : Opens X := ⟨V,o⟩
  let j := OpenPart.inclusion (X := X) U
  have h := OpenPart.immersion (X := X) U
  have r : Below (j.base ⁻¹' E) (m+q) := by
    intro w hw
    rw [open_preimage j h a]
    exact l w.property hw
  have e := jump_meagre (j ≫ f) (analytic_preimage j.hol a) r s
  rw [jumpOn,open_onSet j h f a] at e
  refine ⟨V,o.mem_nhds hx,IsMeagre.mono ?_ e⟩
  rintro _ ⟨z,⟨v,t⟩,rfl⟩
  exact ⟨f.base z,⟨(⟨z,v⟩ : U),t,rfl⟩,rfl⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
