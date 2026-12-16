module

public import ANNS.ChapterII.SoftKernelCorrection
public import ANNS.ChapterII.FlabbyAcyclic

/-! # ANNS II.3.63(ii). Acyclicity of soft sheaves on paracompact Hausdorff spaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable [ParacompactSpace X] [T2Space X] {S : ShortComplex (SheafOfModules.{u} R)}

theorem lift_closed (h : S.ShortExact) (soft : IsSoft R S.X₁)
    {K : Set X} (hk : IsClosed K) {s : Family R S.X₃} (hs : (rule R S.X₃).Along K s) :
    ∃ t, (rule R S.X₂).Along K t ∧ ∀ x ∈ K, mapFamily R S.g t x = s x := by
  have := h.epi_g
  choose U r hx ho hu using local_lifts R S.g hs
  obtain ⟨V,_,hv,hl,hv'⟩ := GermRule.shrink_cover hk U ho
    (fun x hm ↦ Set.mem_iUnion.mpr ⟨⟨x,hm⟩,hx _⟩)
  let D : K → Set X := fun i ↦ closure (V i) ∩ K
  have hc (i : K) : IsClosed (D i) := isClosed_closure.inter hk
  have hd : LocallyFinite D := hl.closure.subset fun _ ↦ Set.inter_subset_left
  have hcov : K ⊆ ⋃ i, D i := by
    intro x hm
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hv hm)
    exact Set.mem_iUnion.mpr ⟨i,subset_closure hi,hm⟩
  let Q := fun (x : X) (b : stalkObj R x S.X₂) ↦ (stalkMap R x S.g).hom b = s x
  apply (rule R S.X₂).closed_induction D Q hc hd hcov
  intro i L t hL ht
  have hr : (rule R S.X₂).Good Q (D i) (r i) :=
    ⟨(rule R S.X₂).along_of_valid (fun y hy ↦ (hu i y (hv' i hy.1)).1),
      fun y hy ↦ (hu i y (hv' i hy.1)).2 hy.2⟩
  exact correct_lift R h soft (hc i) hL s (r i) t hr ht

theorem global_surjective_of_soft_kernel (h : S.ShortExact) (soft : IsSoft R S.X₁) :
    Function.Surjective (S.g.val.app (op ⊤)) := by
  intro s
  have ha : (rule R S.X₃).Along Set.univ (family R S.X₃ (U := ⊤) s) :=
    (rule R S.X₃).along_of_valid (fun x _ ↦ valid_family R S.X₃ _ x trivial)
  obtain ⟨t,ht,he⟩ := lift_closed R h soft isClosed_univ ha
  obtain ⟨U,hu,b,hb⟩ := closed_realize R S.X₂ t isClosed_univ ht
  have eu : U = ⊤ := top_unique (fun x _ ↦ hu (Set.mem_univ x))
  subst U
  refine ⟨b,sec_ext R S.X₃ (U := ⊤) ?_⟩
  intro x hx
  exact (mapFamily_eq R S.g b x hx).symm.trans
    ((congrArg (stalkMap R x S.g).hom (hb x trivial)).trans (he x trivial))

theorem quotient_soft (h : S.ShortExact) (soft : IsSoft R S.X₁)
    (soft₂ : IsSoft R S.X₂) : IsSoft R S.X₃ := by
  apply (soft_iff_germs R S.X₃).mpr
  intro K hk U hu s
  have ha : (rule R S.X₃).Along K (family R S.X₃ s) :=
    (rule R S.X₃).along_of_valid (fun x hx ↦ valid_family R S.X₃ s x (hu hx))
  obtain ⟨t,ht,he⟩ := lift_closed R h soft hk ha
  obtain ⟨b,hb⟩ := soft_extend R _ soft₂ hk ht
  refine ⟨S.g.val.app _ b,fun x hx ↦ ?_⟩
  exact (mapFamily_eq R S.g b x trivial).symm.trans
    ((congrArg (stalkMap R x S.g).hom (hb x hx)).trans (he x hx))

local instance softAdditive : (SheafOfModules.evaluation.{u} R (op ⊤)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

theorem soft_acyclic {A : SheafOfModules.{u} R} (ha : IsSoft R A) :
    definition_3_48 (SheafOfModules.evaluation R (op ⊤)) A := by
  refine acyclic_of_cokernels _ (IsSoft R) ?_ ha
  intro T ht h₁ hi
  exact ⟨(ModuleCat.epi_iff_surjective _).mpr (global_surjective_of_soft_kernel R ht h₁),
    quotient_soft R ht h₁ (flabby_soft R _ (injective_isFlabby R _))⟩

theorem proposition_3_63_ii {A : SheafOfModules.{u} R} (ha : IsSoft R A)
    (q : ℕ) (hq : 0 < q) : IsZero ((sheafCohomology X R ⊤ q).obj A) :=
  soft_acyclic R ha q hq

end SheafModules

end ANNS.ChapterII
