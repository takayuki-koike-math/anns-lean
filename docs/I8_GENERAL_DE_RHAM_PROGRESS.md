# General de Rham and current comparison — v0.43.0

> Historical v0.43.0 scope. [The v0.44.1 guide](I8_DUALITY_AND_GEOMETRY.md) supersedes the limitations on I.8.49 and I.8.53 below.

The main new result is the actual integration comparison on a general oriented manifold.
The map and its bijectivity are proved together; a comparison isomorphism is not
accepted as an input. Chapter I section 8 as a whole remains incomplete.
The authoritative numbered scopes are in [the theorem index](THEOREM_INDEX.md).

| ANNS item | Result established in this increment |
| --- | --- |
| I.8.49 | An explicit triangulation or finite topological good cover proves compact flat-coefficient finite dimensionality and actual integral duality as a continuous linear equivalence, with complementary compact-support dual coefficients and the original C-infinity/LF quotient topologies. The full source theorem remains partial. |
| I.8.53 | Intrinsic integration is an isomorphism from actual native flat-bundle forms to actual LF-current cohomology on every open subset of a general oriented manifold, in complementary form/current degrees. The bundle may be nontrivial. Compact-base compact-current comparison is also proved. The full numbered source statement remains partial. |
| I.8.54 | The original scalar de Rham complex is compared with ordinary singular cohomology of mathlib's actual integer chains, in every degree. The comparison is the actual period integral. |
| I.8.41 | Actual smooth near-simplex chains induce an isomorphism in ordinary integer homology, including torsion. Integration on ordinary homology agrees with the original integral on every smooth cycle. |
| I.8.43 | Contractible manifolds and contractible open subsets have the expected flat-coefficient cohomology. A local parallel frame is constructed, even when the ambient bundle is nontrivial. |
| I.8.55 | Actual scalar LF-current cohomology is ordinary singular cohomology, through the proved intrinsic integration and period maps. |
| I.7.24 | The unrestricted Cech complex of a good open cover computes ordinary singular cohomology for every abelian coefficient group, naturally under coefficient homomorphisms. |
| Chapter-end I.5 | On the actual two-sphere, a finite integer-weighted sum of point masses is the derivative of a current exactly when its total weight is zero. |

## Actual maps and useful entry points

`ANNS.NativeFixedIntegration.generalIntegrationEquiv` is the general ordinary
form-to-current integration isomorphism. Its open-set version and the theorems
in `NativeGeneralRepresentatives` give actual smooth representatives modulo
actual current boundaries, and smooth primitives for current-exact smooth
forms. The oriented atlas and compact exhaustion are explicit data; their
analytic and topological properties are not new external assertions.

`ANNS.NativeFixedIntegration.generalCompactIntegrationEquiv` gives the
compact-current version on a compact base. It retains the signed integer
geometric grading, including both endpoint degrees.

`ANNS.SmoothSingular.deRhamOrdinaryPeriodEquiv` is the original scalar de Rham
to ordinary singular period isomorphism. The accompanying restriction theorem
identifies its smooth-singular restriction with the original integral class.
This scalar comparison does not require orientation. Both general-manifold
entry points assume finite-dimensional smooth charts, Hausdorffness and sigma
compactness; the precise Lean hypotheses are retained in the public declarations.
See the declarations in [SmoothSingularDeRhamComparison](../ANNS/ChapterI/SmoothSingularDeRhamComparison.lean)
for the precise namespace and parameters.

The following downstream files are compiled during every full verification:

| Use | Public entry point | Example |
| --- | --- | --- |
| I.8.53, general flat form/current comparison | `ANNS.NativeFixedIntegration.generalIntegrationEquiv` | [NativeGeneralIntegration](../Examples/NativeGeneralIntegration.lean) |
| I.8.54, ordinary singular periods in all degrees | `ANNS.SmoothSingular.deRhamOrdinaryPeriodEquiv` | [GeneralDeRhamPeriods](../Examples/GeneralDeRhamPeriods.lean) |
| I.8.41, actual smooth/ordinary integer homology | `ANNS.Integral.SmoothSingular.integerHomologyEquiv` | [IntegerSmoothHomology](../Examples/IntegerSmoothHomology.lean) |
| I.7.24, arbitrary abelian coefficients | Actual unrestricted Cech comparison and coefficient naturality | [ArbitrarySingularCoefficients](../Examples/ArbitrarySingularCoefficients.lean) |
| Compact topological Poincare duality from a triangulation | `ANNS.NativeFixedIntegration.compactPrimalPoincareContinuousEquivTriangulation` | [NativeTopologicalPoincare](../Examples/NativeTopologicalPoincare.lean) |
| Noncompact finite-cover consequences and pairing | Actual primal quotient topology and compact-support pairing | [NativeNoncompactFinite](../Examples/NativeNoncompactFinite.lean) |

To cite a result, record the ANNS item, full Lean declaration name, this library
version and the hypotheses used. The theorem index includes each declaration's
source path and line. A whole numbered item marked partial is not certified in
full by citing one of its completed component declarations.

The integer smooth/ordinary comparison and arbitrary-coefficient restriction
are in [IntegralSmoothGeneralComparison](../ANNS/ChapterI/IntegralSmoothGeneralComparison.lean)
and [SmoothSingularArbitraryCoefficients](../ANNS/ChapterI/SmoothSingularArbitraryCoefficients.lean).
They do not require coefficients to be divisible or to form a field.
The actual unrestricted Cech/ordinary comparison is in
[IntegralSmallSingularOpenCover](../ANNS/ChapterI/IntegralSmallSingularOpenCover.lean);
[IntegralGoodCoverNaturality](../ANNS/ChapterI/IntegralGoodCoverNaturality.lean)
proves compatibility with every coefficient homomorphism.

## How geometric inputs are removed

Actual barycentric subdivision and its homotopy preserve the smooth singular
subcomplex. The iterated mesh estimate and relative Lebesgue argument give
small-chain comparison for an arbitrary open cover. Local chart contractions,
the actual integer chain maps and the proved local-to-global comparison then
give smooth/ordinary comparison without triangulation or a smoothing input.

For de Rham periods, compact-neighborhood extension makes local integration
independent of the chosen extension. Stokes, restriction and actual cycle
representatives are retained. A mapping-fiber local-to-global argument permits
noncontractible intersections of the constructed chart cover. The analogous
argument for forms and LF currents proves the nontrivial flat-coefficient
integration comparison. Neither proof assumes existence of a good cover.

The original scalar de Rham quotient topology is Hausdorff: continuous integer
cycle periods separate its classes and express exact forms as an intersection
of closed kernels. The original scalar compact-current evaluation duality
therefore no longer needs next-degree Hausdorffness as a separate hypothesis.

## Finite-dimensional consequences and triangulations

For arbitrary nontrivial flat coefficients, a finite good cover now only needs
topologically contractible nonempty finite intersections. Intersections need
not be contained in a single adapted chart. Actual local parallel gauges and
the actual connection identify their open-form complexes with scalar components.

An actual locally finite triangulation supplies an open-star good cover. On a
compact manifold it is finite. More generally, every compact subset has an
explicit finite-cohomology open-star neighborhood. The corresponding theorems
are in [NativeTopologicalGoodCoverDimension](../ANNS/ChapterI/NativeTopologicalGoodCoverDimension.lean)
and [NativeTriangulatedNeighborhoods](../ANNS/ChapterI/NativeTriangulatedNeighborhoods.lean).

**Existence of a smooth triangulation is not asserted by these theorems.**
It remains an explicitly identifiable geometric input. The earlier permission
to accept that existence theorem is recorded in the input registry; it is not
silently turned into a global Lean axiom. No triangulation is needed for the
general integration or ordinary singular comparison above.

The actual contragredient cocycle is constructed on the original cover in
[FlatDualCocycle](../ANNS/ChapterI/FlatDualCocycle.lean). Its action is inverse
transpose, with no complex conjugation. The actual dual-valued tangent forms,
coordinate changes and connection are identified with primal forms for this
dual cocycle; all degrees, including zero, retain their actual representatives.

[NativeCompactPoincareSupport](../ANNS/ChapterI/NativeCompactPoincareSupport.lean)
exports `compactSupportPoincareEquivTriangulation` and the complementary
dimension formula. Its algebraic pairing is exactly the intrinsic regular
current integral on closed representatives, not a dimension-selected map.
[NativeCompactSupportTopology](../ANNS/ChapterI/NativeCompactSupportTopology.lean)
proves that forgetting compact support on a compact base is a continuous linear
equivalence of the original LF and C-infinity cohomology quotient topologies.
These quotients are Hausdorff once finite dimensionality has been proved.
See [NativeFlatPoincare](../Examples/NativeFlatPoincare.lean) for a downstream use.

[NativePrimalFrechetSpace](../ANNS/ChapterI/NativePrimalFrechetSpace.lean)
uses the canonical evaluation into the coefficient bidual to give the original
primal forms their C-infinity topology. The pointwise section map, coordinate
identity, defining multiindex seminorms and actual connection are proved to
agree; no topology is pulled back along a cohomology isomorphism. The actual
connection is continuous and the resulting cohomology has its quotient topology.

[NativePrimalPoincareTopology](../ANNS/ChapterI/NativePrimalPoincareTopology.lean)
then proves `compactPrimalPoincareContinuousEquivTriangulation` and the
finite-good-cover variant. Both sides are finite dimensional and Hausdorff,
and the continuous linear equivalence is exactly the original integral on
closed representatives. See [NativeTopologicalPoincare](../Examples/NativeTopologicalPoincare.lean).
[NativeCompactPoincareCriteria](../ANNS/ChapterI/NativeCompactPoincareCriteria.lean)
also detects zero classes by all complementary integrals, in either argument;
in positive primal degrees it gives an actual primitive.

For a possibly noncompact base,
[NativePrimalFiniteTopology](../ANNS/ChapterI/NativePrimalFiniteTopology.lean)
proves Hausdorffness of finite-dimensional primal cohomology in its original
C-infinity quotient topology and closed range of the actual primal differential.
A finite topological good cover supplies the finite-dimensional hypotheses.

The compact-support result has a separate geometric hypothesis:
[NativeCompactDiffeomorphicCube](../ANNS/ChapterI/NativeCompactDiffeomorphicCube.lean)
computes the actual compact-support cohomology of adapted smooth cube domains
and proves finite dimensionality on finite covers with such intersections.
It uses the actual compact-support Mayer–Vietoris sequence and its product
quotient, including degree zero. It does not assume the base compact. Mere
topological contractibility is not substituted for the smooth-cube hypothesis
in this compact-support theorem. See
[NativeNoncompactFinite](../Examples/NativeNoncompactFinite.lean).

[NativeGeneralPoincarePairing](../ANNS/ChapterI/NativeGeneralPoincarePairing.lean)
constructs the actual integral pairing between ordinary primal and
compact-support dual-coefficient cohomology on every open subset. Both quotient
descents are proved. Restriction is adjoint to extension by zero, and changing
the compact exhaustion gives the same map.
[NativePoincarePairingCompact](../ANNS/ChapterI/NativePoincarePairingCompact.lean)
proves that this very pairing agrees with the established compact Poincare
isomorphism. Nondegeneracy for general noncompact bases is still separate work.

## Exercises and Appendix

Chapter-end I.5 is checked against Appendix pages 868–869. The proof constructs
a weighted sum of actual integration currents along smooth curves from a
common basepoint. Sphere path connectedness and proved smooth approximation
construct those curves; actual Stokes gives the endpoint formula. Evaluation
on the constant function one proves necessity. This is an explicit alternative
to the Appendix's logarithmic construction and requires no Lelong–Poincare input.
The theorem also permits complex weights, repeated points and an empty family.
See [SpherePointCharges](../Examples/SpherePointCharges.lean).

The Cech total-complex arguments follow the finite-diagonal method of Appendix
A.1. The resulting declarations preserve edge maps, representatives and the
degree-zero endpoints rather than merely proving that two vector spaces have
the same dimension.

Chapter II also advances through the graph-shift exercise and the early
categorical foundations, using the actual mathlib constructions. The new
exercises and the distinction between new results and refinements of previously
proved results are recorded in
[Chapter II foundations](CHAPTER_II_FOUNDATIONS_PROGRESS.md).

## Work still separate

General compact-support form/current comparison on noncompact manifolds and
the finite-type/doubling argument of I.8.49–53 remain. Earlier geometric and
elliptic gaps, including general tubular neighborhoods, arbitrary variable
principal symbols, Rellich localization and the general Hodge identification,
also remain. The exact remaining work is recorded item by item in the index.

No new active external mathematical input is introduced. Proof placeholders
are rejected by the source checks, and the transitive axiom audit permits only
Lean's `propext`, `Classical.choice` and `Quot.sound`. For the final verification
counts and archive evidence, see [the verification record](VERIFICATION.md).
