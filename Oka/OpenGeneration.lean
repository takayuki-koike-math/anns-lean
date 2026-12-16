module

public import Oka.IdealSheaf

/-! Generation on open sets and coherence of finite-type submodules. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}

theorem isFiniteType_of_generators (M : SheafOfModules R)
    (h : ∀ p : Y, ∃ (V : Opens Y), p ∈ V ∧
      ∃ G : (M.over V).GeneratingSections, G.IsFiniteType) : M.IsFiniteType := by
  classical
  choose V hp G hG using h
  let σ : M.LocalGeneratorsData := {
    I := Y
    X := V
    coversTop := by
      intro W p hpW
      exact ⟨W ⊓ V p, homOfLE inf_le_left,
        (Sieve.mem_ofObjects_iff ..).mpr ⟨p, ⟨homOfLE inf_le_right⟩⟩, hpW, hp p⟩
    generators := G }
  exact ⟨⟨σ, { isFiniteType := hG }⟩⟩

def generatingSections_over_of_locally_span (M : SheafOfModules R)
    (V : Opens Y) {I : Type} (s : I → M.val.obj (op V))
    (h : ∀ (W : Over V) (t : M.val.obj (op W.left)) (p : Y), p ∈ W.left →
      ∃ (T : Over V) (f : T ⟶ W), p ∈ T.left ∧
        res M f.left t ∈ Submodule.span (R.obj.obj (op T.left))
          (Set.range (fun i => res M T.hom (s i)))) :
    (M.over V).GeneratingSections :=
  generatingSections_of_covering_span (M.over V) (fun i => sectionOver M V (s i)) (by
    intro W t
    apply over_cover_of_local
    intro p hp
    obtain ⟨T, f, hpT, hspan⟩ := h W t p hp
    exact ⟨T, f, hspan, hpT⟩)

end
end Oka.SiteSections

namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem site_isFiniteType_of_iso {C : Type} [Category C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat]
    [HasBinaryProducts C]
    {R : Sheaf J RingCat} {M N : SheafOfModules R}
    (e : M ≅ N) (h : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := h.exists_localGeneratorsData
  let τ : N.LocalGeneratorsData := {
    I := σ.I, X := σ.X, coversTop := σ.coversTop,
    generators := fun i => (σ.generators i).ofEpi
      ((SheafOfModules.overFunctor R (σ.X i)).mapIso e).hom }
  refine ⟨⟨τ, { isFiniteType := ?_ }⟩⟩
  intro i
  have := hσ.isFiniteType i
  change ((σ.generators i).ofEpi _).IsFiniteType
  infer_instance

end
end Oka.SiteSections

namespace Oka.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coherent_of_mono {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) {M N : SheafOfModules R}
    (i : M ⟶ N) [Mono i] (hM : M.IsFiniteType) (hN : Coherent R N) : Coherent R M := by
  refine ⟨hM, ?_⟩
  intro U n φ
  let F := SheafOfModules.overFunctor R U
  have : Mono ((SheafOfModules.forget (R.over U)).map (F.map i)) := by
    apply PresheafOfModules.mono_of_injective
    intro V
    have : Mono ((SheafOfModules.forget R).map i) := inferInstance
    exact PresheafOfModules.injective_of_mono ((SheafOfModules.forget R).map i)
      (X := op V.unop.left)
  have : Mono (F.map i) := (SheafOfModules.forget (R.over U)).mono_of_mono_map inferInstance
  exact SiteSections.site_isFiniteType_of_iso (kernelCompMono φ (F.map i))
    (hN.2 U n (φ ≫ F.map i))

end
end Oka.AnalyticSheaf
