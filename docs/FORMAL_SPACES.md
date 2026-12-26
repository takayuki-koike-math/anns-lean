# Formal complex spaces and pluriharmonic primitives

[日本語](FORMAL_SPACES.ja.md) · [Models](#models) · [Pointed germs](#pointed-germs) · [Reduced center adjunction](#center-adjunction) · [Compact center](#cofinal-leray) · [Conormal sheaf](#graded-pieces) · [Conormal powers](#hypersurface-powers) · [Formal spaces](#formal-spaces) · [Stein compacta](#stein-compacta) · [Closed subspaces](#closed-formal) · [Completion](#completion) · [Jets](#jets) · [Finite jet topology](#finite-topology) · [Formal cohomology](#formal-cohomology) · [Formal kernel](#formal-kernel) · [Stabilization of kernels](#kernel-stabilization) · [Picard group of a germ](#picard-completion) · [Pluriharmonic primitives](#primitives) · [Build and reuse](../README.md#build-and-reuse)

Every complex space is a formal complex space, including a nonreduced one. To use this result in Lean, pass a proof of `IsComplexSpace R` to `Intrinsic.example_2_9`. For completion along the zero set of a coherent ideal, see [IV.2.18](#completion) and [IV.2.19](#coherent-completion).

<a id="models"></a>

## IV.1.1–7 and IV.1.9–11 · Analytic neighborhood models

A [model](../ANNSUedaBridge/NeighborhoodModelDefinition.lean) consists of a reduced complex space $X$ and a coherent ideal $J$. The radical $\sqrt{J}$ defines the reduced center. The center need not be compact, and $J$ need not be radical.

A representative of a morphism is a holomorphic map on an open neighborhood of the center. The pullback of the target ideal must lie in $J$. Representatives define the same arrow if they agree on a common neighborhood. [IV.1.4](../ANNSUedaBridge/NeighborhoodModelCenter.lean) gives the induced morphism of reduced centers. By [IV.1.7](../ANNSUedaBridge/AnalyticNeighborhoodCriterion.lean), a given arrow is an isomorphism precisely when a biholomorphism representing that arrow identifies the two ideals.

An [analytic neighborhood space](../ANNSUedaBridge/AnalyticNeighborhoodProposition.lean) is the isomorphism class of a model. The isomorphism class of the reduced center is independent of the model.

```lean
import ANNSUedaBridge.NeighborhoodModelProposition
import ANNSUedaBridge.AnalyticNeighborhoodProposition

open ANNS.ChapterIV

#check ANM
#check ANM.center
#check ANM.definition_1_3
#check ANM.lemma_1_4
#check ANM.compose
#check ANM.proposition_1_6
#check ANM.lemma_1_7
#check AnalyticNeighborhoodSpace
#check ANM.proposition_1_10
#check AnalyticNeighborhoodSpace.center
```

<a id="cofinal-leray"></a>

## IV.1.22 · Coherent cohomology along a compact center

[ANNS p. 595](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=613) · [`proposition_1_22`](../ANNSUedaBridge/LerayNeighborhood.lean#L39)

Let F be a coherent sheaf represented on a model with compact reduced center Z. Every finite open covering of a neighborhood of Z admits a finite Leray refinement on a possibly smaller neighborhood. For all q ≥ 0, restriction identifies the colimit of the neighborhood cohomology groups with H^q(Z, j⁻¹F), where j is the inclusion.

The first component of `proposition_1_22 A hF` is the condition from II.3.111. For a given covering, `stein_refinement` supplies Stein opens whose union is the smaller neighborhood. The second component at q states that `Along.comparison` is an isomorphism of abelian groups. Use `JetCohomology.germIso` for the bundled isomorphism and `germIso_apply` for its action on a class represented on a neighborhood.

```lean
import ANNSUedaBridge.LerayNeighborhood

#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.proposition_1_22
#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.cofinal_leray
#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.stein_refinement
```

<a id="graded-pieces"></a>
## IV.2.5 · The conormal sheaf and powers of the defining ideal

The notation $S^n$ on [p. 609 of the notes](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=627) means $I^n/I^{n+1}$. The construction does not assume an identification with a symmetric power of the conormal sheaf.

Fix a neighborhood model `A` with defining ideal $I$. The zeroth jet $i\colon X_0\hookrightarrow X$ may be nonreduced. The coherent module `degree A n` is the pullback of $I^n$ to $X_0$. The [short exact sequence](../ANNSUedaBridge/IdealGradeExact.lean)
$$0\longrightarrow I^{n+1}\longrightarrow I^n\longrightarrow i_*(\mathrm{degree}\ A\ n)\longrightarrow 0$$
identifies its direct image with $I^n/I^{n+1}$. Degree zero gives $\mathcal O_{X_0}$ and degree one gives the conormal sheaf `normalDual A`.

[`centerIso`](../ANNSUedaBridge/IdealGradeNotation.lean) compares these pieces with the inverse image on the reduced center as additive sheaves. The module structure still uses the structure sheaf of the zeroth jet. [`notation_2_5_invariance`](../ANNSUedaBridge/GradeChangeInvariance.lean) identifies the modules in each degree after pullback along the induced isomorphism of zeroth jets, both for shrinking around the center and for a specified isomorphism of models.

```lean
import ANNSUedaBridge.GradeChangeInvariance

open ANNS.ChapterIV.SteinLimit.IdealGrade

#check notation_2_5
#check normalDual
#check degree
#check short
#check zeroIso
#check centerIso
#check pushIso
#check notation_2_5_invariance
#check specified
#check conormalIso
#check restrictDegree
#check restrictConormal
```

<a id="hypersurface-powers"></a>

## IV.2.6 · Graded pieces for smooth hypersurfaces and conormal lines

[ANNS p. 609](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=627) · [`example_2_6_hypersurface`](../ANNSUedaBridge/IdealGradeHypersurface.lean#L91)

For a closed smooth hypersurface of pure dimension d in a Hausdorff second-countable complex manifold of pure dimension d + 1, each graded piece Iⁿ/Iⁿ⁺¹ is invertible and isomorphic to the n-th tensor power of the conormal sheaf. For a smooth curve in a surface this also gives an isomorphism with the sheaf of sections of the n-th power of the dual of the normal line bundle.

`example_2_6_hypersurface` uses the zeroth jet of IV.2.5. `submanifold_tensor` transports the comparison to the given atlas on Z. For a curve, `curve_conormal_iso` uses the dual of the tangent quotient in III.2.145. The proof compares Picard classes and gives the existence of module isomorphisms. It does not identify these with a specified differential or multiplication map. Higher codimension and general symmetric powers are outside this result.

```lean
import ANNSUedaBridge.IdealGradeCurve

#check ANNS.ChapterIV.SteinLimit.IdealGrade.example_2_6_hypersurface
#check ANNS.ChapterIV.SteinLimit.IdealGrade.submanifold_tensor
#check ANNS.ChapterIV.SteinLimit.IdealGrade.example_2_6_curve
#check ANNS.ChapterIV.SteinLimit.IdealGrade.curve_conormal_iso
#check ANNS.ChapterIV.SteinLimit.IdealGrade.hypersurface_pieces
#check ANNS.ChapterIV.SteinLimit.IdealGrade.degreeTensor
#check ANNS.ChapterIV.SteinLimit.IdealGrade.degreeInvertible
```

<a id="pointed-germs"></a>

## IV.1.13 · Pointed analytic germs and germs of holomorphic maps

[Lecture notes, p. 590](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=608) · [Lean](../ANNSUedaBridge/PointedModelBijection.lean#L50)

For $x$ in a reduced complex space $A$, `A.atPoint x` is the model defined by the ideal of $x$. Starting with an analytic subset, `subsetModel` uses its canonical reduced structure.

To give a morphism to the corresponding model at $y$ in $B$ is to give a germ of a holomorphic map sending $x$ to $y$. Use `example_1_13` for this bijection and `example_1_13_comp` for its compatibility with composition.

Shrinking $A$ to an open neighborhood of $x$ preserves the isomorphism class. By `example_1_13_iso`, two such models are isomorphic exactly when a biholomorphism between suitable open neighborhoods takes one marked point to the other.

```lean
import ANNSUedaBridge.PointedModelProposition

open ANNS.ChapterIV.RedCpxSp

#check example_1_13
#check example_1_13_iso
#check example_1_13_shrink
#check example_1_13_comp
#check subsetModel
#check MapGerm
```

<a id="center-adjunction"></a>

## IV.1.14 · A fully faithful left adjoint to the reduced center functor

[Lecture notes, pp. 590–591](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=608) · [Lean](../ANNSUedaBridge/CenterAdjunctionProposition.lean#L33)

Give a reduced complex space $A$ the zero ideal. Its center is all of $A$. For a model $M=(X,I)$ with reduced center $Z(M)$, there is a natural bijection

$$
\mathrm{Hom}_{\mathrm{ANM}}((A,0),M)\ \simeq\ \mathrm{Hom}_{\mathrm{RedCpxSp}}(A,Z(M)).
$$

Indeed, the holomorphic map $A\to X$ representing a morphism pulls $I$ back to zero. Since $A$ is reduced, it also pulls $\sqrt{I}$ back to zero. The map therefore factors uniquely through the reduced center.

Use `centerEquiv` in either direction. The declaration `centerAdjunction` gives the adjunction $E\dashv Z$ for $E(A)=(A,0)$, and `fullyFaithfulE` proves that $E$ is fully faithful.

```lean
import ANNSUedaBridge.CenterAdjunctionProposition

open ANNS.ChapterIV.ANM

#check proposition_1_14
#check centerAdjunction
#check centerEquiv
#check fullyFaithfulE
#check E
#check Z
#check adjunction_equiv
```

<a id="formal-spaces"></a>

## IV.2.7–11 · Formal complex spaces

[ANNS pp. 610–611](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=628) · [Lean examples](../Examples/FormalSpaces.lean)

```lean
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check Intrinsic.IsFormal
#check Intrinsic.sheaf_criterion
#check Intrinsic.stage
#check Intrinsic.example_2_9
#check Intrinsic.definition_2_11
#check Intrinsic.fullyFaithful
```

**IV.2.7.** In a complex locally ringed space $X$, let $\mathfrak n_X$ be the ideal of sections whose value in the residue field at every point of their domain is zero. The [definition](../ANNSUedaBridge/FormalSpaceDefinition.lean) and the [sheaf criterion](../ANNSUedaBridge/FormalSpaceLimit.lean) give two conditions for $X$ to be formal.

1. Each intrinsic thickening $X^{(m)}$ with structure sheaf $\mathcal O_X/\mathfrak n_X^{m+1}$ is a complex space.
2. The natural map $\mathcal O_X \to \varprojlim_m \mathcal O_X/\mathfrak n_X^{m+1}$ is an isomorphism of sheaves.

**IV.2.8.** `Intrinsic.stage R m` gives the space at order $m$. The zeroth stage is reduced. For modules on these stages and the Stein condition, see [IV.2.16](#formal-modules).

**IV.2.9.** On a complex space, $\mathfrak n_X$ is the coherent nilradical. Some power vanishes near each point, so the system stabilizes locally. [The proof](../ANNSUedaBridge/FormalSpaceFull.lean) allows the exponent to vary with the neighborhood.

**IV.2.10.** Let $U\subset\mathbb C^d$ be open. [Completing $U\times\mathbb C^r$ along the zero section](../ANNSUedaBridge/FormalCylinderProposition.lean) gives a formal complex space on $U$. Its ring of sections over each open $V\subset U$ is
$$
\mathcal O(V)[[w_1,\ldots,w_r]].
$$
All coefficients are holomorphic on the same $V$. A germ is a unit precisely when its constant coefficient is nonzero at the point. Taking the quotient by the $(n+1)$st power of the ideal of variables gives the $n$th finite stage. The sheaf is the inverse limit of these stages. The open set $U$ need not be Stein.

On the [formal disc over one point](../ANNSUedaBridge/FormalDiscProposition.lean), the stalk and the ring of global sections are both $\mathbb C[[w_1,\ldots,w_r]]$ for $r\ge 1$. Truncation at order $n$ identifies the finite quotient with the ring of convergent power series modulo $(w_1,\ldots,w_r)^{n+1}$. For $r=1$ the ideal $(w)$ of sections vanishing at the point is nonzero, although the nilradical is zero.

```lean
import ANNSUedaBridge.FormalCylinderProposition
import ANNSUedaBridge.FormalDiscProposition

open ANNS.ChapterIV.JetTopology.FormalCylinder
open ANNS.ChapterIV.JetTopology.FormalDisc

#check example_2_10
#check example_2_10_sections
#check example_2_10_local
#check example_2_10_point
#check example_2_10_truncation
```

**IV.2.11.** [`Intrinsic.FCS`](../ANNSUedaBridge/FormalSpaceCategory.lean) is the full subcategory of formal complex spaces in `LocRingSpC`. The embedding `Intrinsic.embed` of complex spaces is fully faithful. The functor `Intrinsic.thicken m` takes a morphism to the induced holomorphic map at order $m$. For $i\le m$, `Intrinsic.transition` gives compatible maps from stage $i$ to stage $m$.

<a id="stein-compacta"></a>

## IV.2.13–15 · Stein compacta and coherence

[Lecture notes, pp. 611–613](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=629) · [Frisch's theorem](../ANNSUedaBridge/FormalIVFrisch.lean) · [Section rings](../ANNSUedaBridge/FormalIVSectionRings.lean)

Why require a Stein compactum to be semianalytic? Consider $K=\{0\}\cup\{1/n:n=1,2,\ldots\}$ in the complex plane. It has arbitrarily small Stein open neighborhoods. Yet the isolated points yield idempotents that generate a strictly increasing chain of ideals in the ring of germs along $K$. This [example in IV.2.13](../ANNSUedaBridge/SteinSequenceChain.lean) follows the solution on p. 907.

For a Stein compactum $K$ in a formal complex space $X$, let $B_K=\varprojlim_n\Gamma(K,\mathcal O_{X^{(n)}})$ and let $\mathfrak b_K$ be the kernel of projection to order zero. **IV.2.14** proves that $B_K$ is Noetherian, separated and complete for the $\mathfrak b_K$-adic topology. Projection induces an isomorphism
$$
B_K/\mathfrak b_K^{n+1}\simeq\Gamma(K,\mathcal O_{X^{(n)}}).
$$
Restriction from a larger Stein compactum is flat. Shrinking $K$ around $x$ gives the stalk $\mathcal O_{X,x}$ as a direct limit. The map from $B_K$ to this stalk is flat when $x$ lies in the interior of $K$.

**IV.2.15** gives coherence of the structure sheaf and Noetherianity of all stalks. For just this proposition, import `ANNSUedaBridge.FormalIVCoherentStalks`.

```lean
import ANNSUedaBridge.FormalIVSectionRings
import ANNSUedaBridge.FormalIVSimultaneous
import ANNSUedaBridge.SteinSequenceChain

open ANNS.ChapterIV.SteinLimit

#check ANNS.ChapterIV.SteinSequence.mini_exercise_2_13
#check Frisch.frisch
#check lemma_2_14
#check proposition_2_15
#check Compact.stein_stage
#check Compact.simultaneous_basis
```

<a id="formal-modules"></a>

## IV.2.16 · Coherent modules, compatible systems and Theorems A and B

**Part (i), forward direction.** Pulling a coherent module $F$ back to each finite stage gives a coherent module. The canonical map from $F$ to the inverse limit of their direct images is an isomorphism. Over any open set, a [compatible family of sections](../ANNSUedaBridge/FormalIVAnalyticSystem.lean) determines a unique section of $F$.

**Part (i), converse.** Let $F_n$ be coherent on the finite stage $X^{(n)}$, with compatible transition maps. Suppose that for $n\le m$ the induced map
$$
\mathcal O_{X^{(n)}}\otimes_{\mathcal O_{X^{(m)}}} F_m \longrightarrow F_n
$$
is an isomorphism. This [tensor product condition](../ANNSUedaBridge/FormalIVTensorTransition.lean) can be [checked on stalks](../ANNSUedaBridge/FormalIVTensorTest.lean). The inverse limit of the direct images is coherent, and the canonical comparison from its restriction to each stage to $F_n$ is an isomorphism. The [two directions together](../ANNSUedaBridge/FormalIVAdicCorrespondence.lean) also give an isomorphism of the systems of finite quotients that respects all projections.

**Part (ii), Theorem A.** If the zeroth stage is Stein, all finite stages are Stein and global sections generate each stalk of $F$. The [compact version](../ANNSUedaBridge/FormalIVCartanA.lean) gives one finite tuple of global sections that works throughout a neighborhood of any given compact set.

**Part (ii), Theorem B.** Under the same Stein hypothesis on the zeroth stage, every coherent module $F$ on the formal complex space $X$ satisfies $H^q(X,F)=0$ for every $q>0$. The [vanishing proof](../ANNSUedaBridge/FormalIVCartanB.lean) includes the passage from the finite stages to the inverse limit. The following import gives [both parts of the theorem](../ANNSUedaBridge/FormalIVTheorem.lean).

```lean
import ANNSUedaBridge.FormalIVTheorem

open ANNS.ChapterIV.SteinLimit.FormalModules

#check theorem_2_16
#check theorem_2_16_i
#check theorem_2_16_i_converse
#check AnalyticFamily.tensor_stalk_iff
#check analytic_complete
#check sections_unique
#check theorem_2_16_ii
#check theorem_2_16_ii_A
#check theorem_2_16_ii_B
#check compact_cartanA
```

<a id="closed-formal"></a>

## IV.2.17 · Closed formal subspaces

A coherent ideal on a formal complex space defines a closed formal subspace. The [construction](../ANNSUedaBridge/FormalConsequencesClosed.lean) identifies the underlying support, the inverse image of the quotient sheaf, the quotient stalks and their residue fields as in (156). The proof lifts sections on a common Stein neighborhood and uses the Noetherian stalks from IV.2.15.

```lean
import ANNSUedaBridge.FormalConsequencesClosed

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check proposition_2_17
#check proposition_2_17_with_formula_156
```

<a id="completion"></a>

## IV.2.18 · Completion along a coherent ideal

[ANNS pp. 614–615](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=632) · [Lean examples](../Examples/FormalSpaces.lean) · [Finite jets and stalks](JET_LIMIT.md)

Let $J$ be a coherent ideal on a complex space $X$, and write $j:Z\hookrightarrow X$ for the inclusion of the support of $\mathcal O_X/J$. On $Z$ take the sheaf

$$
\widehat{\mathcal O}_{X,J}=\varprojlim_n j^{-1}(\mathcal O_X/J^{n+1}).
$$

[IV.2.18](../ANNSUedaBridge/FormalAdicProposition.lean) shows that this sheaf makes $Z$ a formal complex space for every coherent ideal $J$, including a nonradical one. The canonical morphism to $X$ induces an injection $\mathcal O_{X,p}\hookrightarrow(\widehat{\mathcal O}_{X,J})_p$ at every $p\in Z$.

```lean
import ANNSUedaBridge.FormalAdicProposition
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

#check proposition_2_18
#check inclusion_injective
#check projectMap_closed
#check projectMap_over
#check intrinsic_radical
#check intrinsic_near
#check intrinsic_eq_ker
```

- Each finite thickening defined by $J^{n+1}$ [embeds as a closed subspace](../ANNSUedaBridge/FormalSpaceClosedJets.lean) of the completion. The embeddings [commute with the transition maps](../ANNSUedaBridge/FormalSpaceCocone.lean) and [recover the maps to $X$](../ANNSUedaBridge/FormalSpaceFiniteOver.lean).
- Let $K_{n,p}$ be the kernel of reduction to stage $n$ on the completed stalk. The [intrinsic vanishing ideal](../ANNSUedaBridge/FormalSpaceRadical.lean) there is $\sqrt{K_{n,p}}$. For fixed $n$, some power of the intrinsic ideal lies in the reduction kernel. [The exponent can be chosen uniformly near $p$](../ANNSUedaBridge/FormalSpaceCofinal.lean). If $J_p$ is radical, the intrinsic ideal at $p$ equals $K_{0,p}$.

The target of `inclusion_injective` is the **stalk of the completed sheaf**. Passing from that stalk to the completion of the local ring is a second map. [IV.2.20](JET_LIMIT.md) shows how the second map can fail to be surjective.

<a id="coherent-completion"></a>

## IV.2.19 · Completion of coherent modules

The section and truncation constructions in the source comments that refer to IV.2.17 belong to the discussion of completion before IV.2.19. The closed formal subspace result itself is [IV.2.17](#closed-formal).

Let $F$ be a coherent module on $X$. Its completion is coherent on the formal space of IV.2.18, and completion preserves short exact sequences of coherent modules. Let $\widehat J$ denote the ideal generated by the image of $j^{-1}J$. There are natural isomorphisms

$$
\widehat F\simeq\widehat{\mathcal O}_{X,J}\otimes_{j^{-1}\mathcal O_X}j^{-1}F,\qquad
\widehat F/\widehat J^{n+1}\widehat F\simeq j^{-1}(F/J^{n+1}F).
$$

The second isomorphism commutes with the projections and the transition maps. At each point of $Z$ the map on stalks induced by the canonical morphism to $X$ is flat. For the [functor on coherent modules](../ANNSUedaBridge/FormalConsequencesCompletion.lean) and the [full statement with naturality](../ANNSUedaBridge/FormalConsequencesProposition.lean), use the following declarations.

```lean
import ANNSUedaBridge.FormalConsequencesProposition

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

#check proposition_2_19
#check coherentCompletion
#check coherentTensorIso
#check proposition_2_19_natural
```

<a id="jets"></a>

## IV.2.1, 3, 21, 23 and 25–26 · Finite and formal jets

The [jet of order $n$](../ANNSUedaBridge/FiniteModelProposition.lean) is the complex space cut out by $J^{n+1}$. The [formal jet](../ANNSUedaBridge/FormalJetFunctorProposition.lean) is the completion along $J$. Both constructions are functorial in the model. The maps from the finite stages to the formal jet commute with the induced maps. An isomorphism of models gives compatible isomorphisms of all these jets. The construction in IV.2.25 checks [compatibility of maps from the stages](../ANNSUedaBridge/FormalColimitProposition.lean) on sections over open sets.

[IV.2.23](../ANNSUedaBridge/FormalAmbientMonoProposition.lean) concerns two coherent ideals on the same complex space with the same zero set. There is a unique isomorphism between their completions over the original space. The finite jets can differ.

```lean
import ANNSUedaBridge.FiniteModelProposition
import ANNSUedaBridge.FormalJetFunctorProposition
import ANNSUedaBridge.FormalAmbientMonoProposition

open ANNS.ChapterIV
open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check ANM.jet
#check ANM.proposition_2_3
#check ANM.formalJet
#check FormalSpace.Support.proposition_2_23
#check FormalSpace.Support.proposition_2_23_unique
#check FormalSpace.Colimit.isColimit
#check ANM.proposition_2_25
#check ANM.proposition_2_26
#check ANM.proposition_2_26_iso
```

<a id="finite-topology"></a>

## IV.2.27 · Cohomology of finite jets and its natural topology

[ANNS p. 619](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=637) · [`natural_2_27`](../ANNSUedaBridge/JetNeighborhoodProposition.lean#L70)

For a coherent sheaf on a neighborhood model with compact reduced center, the cohomology of every finite jet is finite-dimensional and Hausdorff in every degree. The topology agrees with the one in (218) for the corresponding quotient sheaf on the ambient space. Restriction (282) is continuous for the locally convex final topology induced by the Čech quotients of all finite Stein covers of neighborhoods of the center.

The map `derivedEquiv` compares the jet on the center with the quotient by I^(μ+1) on the ambient space. The quotient has compact support even when the ambient space is noncompact. This is where Cartan–Serre finiteness applies. For a specified cofinal family, `natural_eq_germ` compares the final topology obtained from the cohomology of the open neighborhoods in (218) with the one used in `proposition_2_27`. Use `realized_topology` for the existence of a cofinal sequence on the fixed model.

```lean
import ANNSUedaBridge.JetNeighborhoodRange

#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_27
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_eq_germ
#check ANNS.ChapterIV.SteinLimit.JetCohomology.realized_topology
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_27
#check ANNS.ChapterIV.SteinLimit.JetCohomology.continuous_rho
#check ANNS.ChapterIV.SteinLimit.JetCohomology.jet_intrinsic
#check ANNS.ChapterIV.SteinLimit.JetCohomology.derivedEquiv
```

<a id="formal-cohomology"></a>

## IV.2.28 · Formal cohomology as an inverse limit of cohomology groups of finite jets

[ANNS p. 619](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=637) · [`proposition_2_28`](../ANNSUedaBridge/JetCohomologyProposition.lean#L48)

For a coherent sheaf F on a neighborhood model with compact reduced center, cohomology of the completion of F is naturally isomorphic, over ℂ, to the inverse limit of the cohomology groups of its finite jets. This holds in every degree, including zero. The ideal defining the jets need not be radical. Naturality here concerns morphisms of coherent sheaves on the fixed model.

Use `linear_283` to work with compatible sequences and `unique_formal_class` to recover a class from its projections. For the inverse limit in `ModuleCat ℂ` use `module_283`. The projections recover restriction (282) by `module_283_rho`. The comparison `natural_283` is natural in coherent sheaves on the model. No topological isomorphism is asserted.

```lean
import ANNSUedaBridge.JetComparisonFamilies
import ANNSUedaBridge.JetCohomologyProposition

#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_28
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.linear_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.unique_formal_class
#check ANNS.ChapterIV.SteinLimit.JetCohomology.module_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.module_283_rho
#check ANNS.ChapterIV.SteinLimit.JetCohomology.coefficient_quotient
#check ANNS.ChapterIV.SteinLimit.JetCohomology.derived_283
```

<a id="formal-kernel"></a>

## IV.2.29 · The kernel of restriction to the formal completion

[ANNS p. 620](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=638) · [`definition_2_29`](../ANNSUedaBridge/JetKernelDefinition.lean#L70)

For a coherent sheaf on a neighborhood model with compact reduced center, Kfor is the kernel of restriction to the completion. In each cohomological degree it equals the intersection of the kernels of restriction to all finite jets. The equality holds for complex subspaces on the center and for additive subgroups in the direct limit over neighborhoods.

Use `rhoHat_zero_iff` to test a single class. To start with an element of the direct limit over neighborhoods, use `germIso` and `equation_284_germs`. The comparison with each finite jet is `germRhoHat_proj`.

```lean
import ANNSUedaBridge.JetKernelGerms

#check ANNS.ChapterIV.SteinLimit.JetCohomology.definition_2_29
#check ANNS.ChapterIV.SteinLimit.JetCohomology.Kfor
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_284
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_284_germs
#check ANNS.ChapterIV.SteinLimit.JetCohomology.rhoHat_zero_iff
#check ANNS.ChapterIV.SteinLimit.JetCohomology.germIso
```

<a id="kernel-stabilization"></a>

## IV.2.30 · When a finite jet detects the kernel of formal restriction

[ANNS p. 620](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=638) · [`natural_2_30_i`](../ANNSUedaBridge/JetNeighborhoodRange.lean#L53)

For a coherent sheaf with compact reduced center, if degree-q cohomology is finite-dimensional, the kernels of finite restriction eventually equal Kfor. The induced map from the quotient by Kfor to the image is then a topological vector space isomorphism. In infinite dimension every finite restriction has nonzero kernel, but their intersection vanishes if formal restriction is injective. In the non-Hausdorff case Kfor is nonzero.

Use the locally convex final topology from the finite Stein covers in IV.2.27. For (i), the image carries the subspace topology. For (ii), the Lean proof of nontriviality works without a Hausdorff hypothesis. Use `natural_2_30_i` and `natural_2_30_iii` to work with the topology of a specified cofinal family on the same model.

```lean
import ANNSUedaBridge.JetNeighborhoodRange

#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_30_i
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_30_ii
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_30_iii
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_30_i
#check ANNS.ChapterIV.SteinLimit.JetCohomology.stable_kernel
```

<a id="picard-completion"></a>

## IV.6.9 · The Picard group of a neighborhood germ and completion

[ANNS p. 652](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=670) · [`equation_304`](../ANNSUedaBridge/PicardNeighborhoodIso.lean#L54)

Fix an analytic neighborhood model (X, I) with compact reduced center Z. The direct limit of the Picard groups of open neighborhoods identifies with the direct limit of H¹(V, O_V^×) over the same neighborhoods, with H¹(Z, j⁻¹ O_X^×), and with Pic(Z, j⁻¹ O_X). Completion induces a homomorphism to the Picard group of the formal completion. On cohomology this is the map of units in (305).

In (304), the coefficients retain convergent ambient germs along Z. The ideal I may be nonradical. `picardToLimit_apply` computes the comparison on an open neighborhood. `rho_line` computes the image of a representative under the formal inclusion. For a line on the entire model, `rho_completed` identifies the result with the inverse-limit completion of IV.2.19. `rho_pic` identifies the homomorphism with pullback along the map of ringed spaces given by completion. No injectivity or surjectivity of the completion homomorphism is asserted. For an application to a suspension, see [IV.7.3](SUSPENSION.md).

```lean
import ANNSUedaBridge.PicardCompletionMap

#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_304
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_304_pic
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.picardToLimit
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.picardToLimit_apply
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.rho
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_305
```

<a id="primitives"></a>

## V.4.7–8 · Pluriharmonic primitives

[ANNS pp. 728–730](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) · [Lean examples](../Examples/UedaPrimitives.lean) · [Ueda theory](UEDA.md)

These lemmas occur in the proof of Ueda’s finite type theorem. Their Lean names remain in the Chapter III namespace. Search by `V.4.7` or `V.4.8` to find the corresponding declarations.

```lean
import ANNS.ChapterIII.FlatLinePrimitive
import ANNS.ChapterIII.JetPrimitive

#check ANNS.ChapterIII.FlatPrimitive.lemma_4_7
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8_prescribed
```

**V.4.7.** On a compact Kähler manifold with a unitary flat holomorphic line bundle, choose an open cover subordinate to the flat frames. Given a holomorphic Čech 1-cocycle $a$, [`lemma_4_7`](../ANNS/ChapterIII/FlatLinePrimitive.lean) supplies pluriharmonic functions $h_i$ with $\rho_{ij}h_j-h_i=a_{ij}$ in frame $i$. The first example extracts this identity and smoothness from `Primitive`.

**V.4.8.** Let the center be a smooth compact Kähler hypersurface. Choose adapted product coordinates, defining functions of order $\mu$ with unitary transitions and unitary flat coefficients. For $0\le k\le\mu$, suppose the coboundary of a holomorphic 1-cochain $a$ vanishes to normal order at least $k+1$. [`lemma_4_8`](../ANNS/ChapterIII/JetPrimitive.lean) gives the polynomial in (366),

$$
h_i(z_i,w_i)=\sum_{p+q\le k} c_{i,p,q}(z_i)\,w_i^p\,\overline{w_i}^{\,q},
$$

with pluriharmonic coefficients. The error $a-\delta h$ is $O(|w_i|^{k+1})$ near each compact subset of an overlap on the center. If you already have a pluriharmonic primitive on the center, use `lemma_4_8_prescribed` to keep it as the constant term. The second example reads off `Conclusion.prescribed` and `Conclusion.bound`.
