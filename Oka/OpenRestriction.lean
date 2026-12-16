module

public import Oka.FiniteCohomology

/-! Restriction to an open subspace is exact, preserves flasque sheaves and preserves coherence. -/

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
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}

namespace Open
variable (U : Opens X) {Y Z : Opens U}


abbrev inc : Opens U ⥤ Opens X := (Opens.isOpenEmbedding (X := TopCat.of X) U).functor
instance inc_cont : (inc U).IsContinuous (Opens.grothendieckTopology U)
    (Opens.grothendieckTopology X) := (Opens.isOpenEmbedding (X := TopCat.of X) U).functor_isContinuous

abbrev up (Y : Opens U) := (inc U).obj Y
abbrev down (W : Opens X) : Opens U := ⟨Subtype.val ⁻¹' W,W.isOpen.preimage continuous_subtypeVal⟩
theorem up_mem (x : U) : x.val ∈ up U Y ↔ x ∈ Y :=
  ⟨by rintro ⟨z,hz,h⟩; rwa [← show z = x from Subtype.ext h],fun hx => ⟨x,hx,rfl⟩⟩
theorem up_le : up U Y ≤ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
theorem up_mono (j : Y ≤ Z) : up U Y ≤ up U Z := image_mono j
theorem up_top : U ≤ up U ⊤ := fun x hx => ⟨⟨x,hx⟩,trivial,rfl⟩
theorem lift (i : W ≤ up U Y) : down U W ≤ Y := fun x hx => (up_mem U x).mp (i hx)
theorem cut (W : Opens X) : up U (down U W) ≤ W := by rintro _ ⟨x,hx,rfl⟩; exact hx
theorem down_le (i : W ≤ U) : W ≤ up U (down U W) := fun x hx => ⟨⟨x,i hx⟩,hx,rfl⟩
theorem up_down (i : W ≤ U) : up U (down U W) = W := le_antisymm (cut U W) (down_le U i)

abbrev ab : AbSheaf X ⥤ AbSheaf U :=
  (inc U).sheafPushforwardContinuous AddCommGrpCat
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)

theorem epi {F G : AbSheaf X} (a : F ⟶ G) (ha : Epi a) : Epi ((ab U).map a) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
  intro V s y hy
  obtain ⟨W,i,hw,t,ht⟩ := aa_lift a ha (U := up U V) s y ((up_mem U y).mpr hy)
  refine ⟨down U W,lift U i,⟨rr F (cut U W) t,?_⟩,hw⟩
  change aa a _ (rr F (cut U W) t) = rr G (up_mono U (lift U i)) s
  rw [← rr_aa,ht,rr_rr]

theorem shortExact {S : ShortComplex (AbSheaf X)} (hs : S.ShortExact) :
    (S.map (ab U)).ShortExact := by
  have hm := hs.mono_f
  exact ShortComplex.ShortExact.mk'
    (hs.exact.map_of_mono_of_preservesKernel (ab U) hm inferInstance)
    (inferInstanceAs (Mono ((ab U).map S.f))) (epi U S.g hs.epi_g)

theorem flasque {F : AbSheaf X} (h : TopCat.Sheaf.IsFlasque F) :
    TopCat.Sheaf.IsFlasque ((ab U).obj F) where
  epi {_ _} i := h.epi ((inc U).op.map i)

abbrev ring (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) :=
  ((inc U).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).obj R

abbrev restrict (M : SheafOfModules.{0} R) : SheafOfModules.{0} (ring U R) :=
  (SheafOfModules.pushforward (F := inc U) (R := R) (𝟙 (ring U R))).obj M

abbrev sec (M : SheafOfModules.{0} R) (Y : Opens U) :
    Sec (restrict U M) Y ≃+ Sec M (up U Y) := AddEquiv.refl _

theorem finite (h : M.IsFiniteType) : (restrict U M).IsFiniteType := by
  apply SiteSections.isFiniteType_of_generators
  intro p
  obtain ⟨W,hp,I,fi,g,hg⟩ := SiteSections.getSections M h p
  let V := down U W
  let s := fun j => (sec U M V).symm (rst M (cut U W) (g j))
  suffices hspan : ∀ (B : Over V) (t : Sec (restrict U M) B.left) (q : U), q ∈ B.left →
      ∃ (T : Over V) (k : T ⟶ B), q ∈ T.left ∧
        SiteSections.res (restrict U M) k.left t ∈ Submodule.span
          ((ring U R).obj.obj (op T.left))
          (Set.range (fun j => SiteSections.res (restrict U M) T.hom (s j))) from
    ⟨V,hp,SiteSections.generatingSections_over_of_locally_span _ _ s hspan,
      { finite := inferInstanceAs (Finite I) }⟩
  intro B t q hq
  obtain ⟨T,j,l,ht,b,hb⟩ := hg (up U B.left) ((up_mono U B.hom.le).trans (cut U W))
    (sec U M _ t) q ((up_mem U q).mpr hq)
  let Q : Over V := Over.mk (homOfLE ((lift U j).trans B.hom.le))
  let k : Q ⟶ B := Over.homMk (homOfLE (lift U j))
  refine ⟨Q,k,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨fun i => ρ R (cut U T) (b i),?_⟩⟩
  apply (sec U M Q.left).injective
  rw [map_sum]
  change (∑ i, ρ R (cut U T) (b i) • rst M (up_mono U Q.hom.le) (rst M (cut U W) (g i))) =
    rst M (up_mono U (lift U j)) (sec U M _ t)
  change (∑ i, b i • rst M l (g i)) = rst M j (sec U M _ t) at hb
  have he := congrArg (rst M (cut U T)) hb
  rw [rst_sum,rst_rst] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro l' _
  rw [rst_smul,rst_rst,rst_rst]
  rfl

theorem relations (h : Coherent R M) [Fintype I] (s : I → Sec (restrict U M) Y)
    (p : U) (hp : p ∈ Y) :
    Solved (ring U R) Y p I (fun i b => Equation (restrict U M) s i b) := by
  let t := fun i => sec U M Y (s i)
  obtain ⟨V,i,hpV,L,fl,G,hG,hgen⟩ :=
    solved M _ h t p ((up_mem U p).mpr hp)
  refine ⟨down U V,lift U i,hpV,L,fl,fun l j => ρ R (cut U V) (G l j),?_,?_⟩
  · intro l
    unfold Equation
    apply (sec U M _).injective
    rw [map_sum,map_zero]
    change (∑ j, ρ R (cut U V) (G l j) • rst M (up_mono U (lift U i)) (t j)) = 0
    exact Equation.restrict M (hG l) (cut U V)
  · intro W j a ha q hq
    have he : Equation M t (((up_mono U j).trans (cut U V)).trans i) a := by
      unfold Equation at ha ⊢
      have h' := congrArg (sec U M W) ha
      rw [map_sum,map_zero] at h'
      exact h'
    obtain ⟨T,k,ht,b,hb⟩ := hgen (up U W) ((up_mono U j).trans (cut U V))
      a he q ((up_mem U q).mpr hq)
    refine ⟨down U T,lift U k,ht,fun l => ρ R (cut U T) (b l),?_⟩
    intro u
    have hd := congrArg (ρ R (cut U T)) (hb u)
    change (∑ l, ρ R (cut U T) (b l) * ρ R (up_mono U ((lift U k).trans j))
        (ρ R (cut U V) (G l u))) = ρ R (up_mono U (lift U k)) (a u)
    simpa only [map_sum,map_mul,Transfer.rr] using hd

theorem coherent (h : Coherent R M) : Coherent (ring U R) (restrict U M) := by
  refine ⟨finite U h.1,?_⟩
  intro V n φ
  exact kernel_of_solved _ _ φ (fun p hp => relations U h _ p hp)

end Open

end Oka.Stein
