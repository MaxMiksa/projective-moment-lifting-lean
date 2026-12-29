# Projective Moment Lifting

[![Lean verification](https://github.com/MaxMiksa/projective-moment-lifting-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/MaxMiksa/projective-moment-lifting-lean/actions/workflows/ci.yml)

Lean 4 formalization of results by **Zheyuan Kong**.

## Scope and coverage boundary

The main results listed below are verified 100% end-to-end in Lean, with no external mathematical assumptions. The scope is the stated results, not every intermediate proof method or numerical refinement in the research notes.

- **Finite quotient.** Independent Gamma variables, grouping, Haar rotations, latitude disintegration and simultaneous selection give the finite-dimensional bounds. In real dimension three the three explicit list laws also give a linear selection of norm at most four. The real upper bounds are strictly below 3.1972 in dimension three, at most 5/2 in dimension four, strictly below 2.45 in dimension five, 2.432 in dimension seven, and 2.448 in dimension six and all dimensions from eight. The complex bound is at most three in dimension three, strictly below 2.746 in dimension four, 2.732 in dimensions five through twenty-four, and 2.739 from dimension twenty-five. In dimension four both quotients are at least 40104261/20052005, strictly above 2 + 1/80000.
- **Linear right inverses.** The optimal total variation operator norm is three over the complex field in dimension three, but strictly above 3.048 over the reals. In dimension four it is 5/2 over the reals and strictly above 2.548 over the complex field. These infima cover all bounded real-linear right inverses on the kernel of the moment map, without an equivariance or kernel representation hypothesis. They are different from the costs of lifting individual measures.
- **High-dimensional quotient.** In both fields the quotient tends to two, with error of order at most the square root of the logarithm divided by the seventh root of the dimension. A deterministic adaptive sample converts a common local matrix fit into a uniform fit.
- **Normal densities.** The best uniform coefficient on sequence space is three. The proof includes the small-defect obstruction, the upper estimate and the comparison of basis formulations.
- **Parseval frames.** For each dimension at least three, the fixed-target supremum is the dimension times the anchored isotropic cost minus one. The cost uses genuine finite Borel measures with equality of projector marginals. Its continuous-test, Borel-test and total-variation definitions agree. The anchor is arbitrary. The simplex yields twice the dimension minus one, and the tetrahedral test yields seven in dimension three. In that dimension the upper bounds are 583/47 over the reals and 37/3 over the complex field.
- **Parseval growth.** In both fields the leading coefficient is two, with error at most of order dimension divided by its logarithm. Integration along spherical arcs supplies the fourth moment; the Gaussian comparison lemma is not an input.
- **Double trines.** The exact cost is three from dimension four. In dimension three it is 14/3 over the complex field, and between 14/3 and 6.00000000032 (strict upper end) over the real field. The quotient in dimension three is at least 7/3 in both fields.
- **Equal weights.** Finite isotropic probabilities on distinct lines with equal weights are weakly dense. Restricting the numerator to finite equal-norm Parseval families without repeated rays preserves the supremum in each field.
- **Local oscillation.** For bounded Borel ray data in either field, the distance to quadratic forms is at most forty times the supremum of the total oscillation over orthogonal three-dimensional blocks, hence at most eighty times the basis half-width.
- **Positive orthant and recoil.** For any probability mixture of completions of the flat column, the main difference has cost at least twice the distinguished mass for positive displacements. The upper estimates are the smaller of a mass bound and a trace bound; the recoil has both a mass bound and twice the quotient fit bound. Both main endpoint prices are exact.

## Proof architecture

![Proof architecture](docs/proof-architecture.svg)

**How the pieces fit together (in plain terms):**
1. **From latitude to a selection** (`Completion`, `Beta`, `Latitude`, `Tail`, `Exceptional`, `Grouped`, `CountableLift`, `Borel`, `Selection`, `Variation`, `Kernels`, `Finite`): The measurable row completion works over both fields. The shifted laws act on arbitrary bounded measurable tests. Separating the common term gives different bounds for the selection and the pointwise projection.
2. **Sharp witnesses** (`Triangles`, `Quotient`, `Transport`, `Matching`, `Atomic`, `Simplex`, `Extrema`): A continuous cubic certificate tests every basis. An explicit signed list of bases realizes the transport cost in dimensions at least four.
3. **Passage to a density** (`Positive`, `Restriction`, `Transfer`, `Density`, `SequenceSpace`, `Representation`, `Sphere`): Pin one ray at a time, replace eigenvalues before taking a limit, and correct the limiting trace only once.
4. **Other estimates** (`Parseval`, `Duality`, `Discretization`, `LinearBounds`, `Budget`, `Orthant`, `Repeated`): Centering gives the anchor shift. The local estimates keep track of the sum of the block costs.

5. **Geometry and frames** (GammaRatio, Dirichlet, Haar, OrbitLaw, GroupedBasis, Pointwise, Measured, Realized, Coordinates, Families, Concrete): A common random rotation completes the prescribed row. The expectation estimate descends to the range of the basis sum, and discretization preserves a test and the entire moment simultaneously.
6. **Improved bounds** (Blocks, DimensionBounds, Slopes, TrineBounds, Tetrahedron, TetraTest, Intervals): Scalar mixture estimates, separating tests and exact finite certificates are kept distinct from transport costs.
7. **Sharp density and rates** (Peaks, SharpDensity, Empirical, Rates, HighOrder): The two-peak lower bound matches the uniform density coefficient. The abstract rate calculations are instantiated by the local fitting and high-moment arguments below.

8. **Simultaneous selection** (ListLaws, ProjectiveModel, Simultaneous, GammaBounds): The random lists give Markov kernels into ordered orthonormal bases on a measurable ray section. They yield a single countably additive right inverse for every grouped plan. Centering transfers homogeneous estimates to the discrete fixed-target supremum.
9. **Low dimensional certificates** (Curves, Compensation, HitFrame, TrineLift, OrbitChecks, Residues, SeedGraph, ExactLift, RealIntegral, JointBound, RealSeeds, ComplexSeeds): Algebraic propagation, signed transport, and real analytic bounds have separate statements.

10. **Anchored transport** (SignedExtension, Prices, Identification, AnchorDual, AnchorUpper, ProjectiveCost, AnchorIdentity): Extend continuous tests on the compact frame space, identify the Borel marginals and transfer the signed estimate back to nonnegative Parseval ratios.
11. **Local fitting** (LocalFit, TraceFitPrice, Sampling, CompressionLimit, CompressionRates): Control residual traces on small spans and sum the potential increments from violated constraints.
12. **High moments** (PlaneScale, PlaneGeodesic, PlaneOrthogonal, PlaneFourth, HigherLift): Combine great-circle integration and conditional moments with disjoint changes of basis and adjacent Beta shifts.
13. **The real trine** (GramIdentity, PolarCoordinates, ChartSphere, SpectralPolynomial, ContinuousGap, RealCeiling): Use the polynomial spectral gap and uniform approximation, then the exact Gram identity and a signed-measure separation argument. A second proof (ModalLow, SpectralParseval, ModalIdentity) constructs the actual infinite series of modal energies and discharges all five inputs of the finite estimate.
14. **Weighted discount** (WeightedCounting, WeightedMoments, Discount): Tilt the three-coordinate counting identity and bound the centered correction by the square root of its variance.
15. **Orthogonal blocks** (LocalThree, AxisPeel, BlockAssembly, BlockEstimate): Fit three-dimensional restrictions, peel off three axes and assemble the tail recursively. BlockFamilies identifies the budget with the supremum over finite orthogonal families.
16. **Equal weights** (EqualCorrection, UniformPackets, UniformDensity, UniformGamma): Round a finite barycenter and move the slots to fresh rays. Disjoint correction packets remove the moment defect exactly. Continuous duality transfers the approximation to the Borel supremum.
17. **Orthant measures** (OrthoRows, OrthoMeasures, OrthoCaps, OrthoBounds): Regroup the original marginals using the common quadratic moment. This bypasses a tree estimate and yields the stronger mass coefficients `2U+2` and `4U+2` for the main difference and recoil. The marked column is fixed almost surely; all other columns may be dependent.
18. **Linear selection prices** (MovingPrice, MovingJoint, RadialCubature, MovingEstimate, MovingReversal): Test a right inverse on moving atoms corrected by a finite grid. An iterated scalar limit separates the singular frame costs; exact reproduction cancels the grid correction. This avoids integrating an arbitrary operator against a family of atoms.
19. **Real dimension three** (CyclicRotate, AxisPolyFunk, OrbitRecovery, OrbitQuotient): The first thirty-one nonconstant, nonquadratic even modes use twelve rotated frames. The remaining modes use their common last column. Orthogonality keeps the two energy estimates separate. The limiting step pairs the correction with bounded Borel tests.
20. **Finite certificates** (FreeLower, OddQuotient, ElevatedQuotient, AngularCeiling, TripleGamma): A compensated witness gives the strict four-dimensional gap. Signed partitions, angular moment estimates and extraction of triples give the upper bounds.

## Reproduce the verification

With `elan` installed, run from the repository root (Lean v4.19.0 and Mathlib v4.19.0):

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the types and reports the logical dependencies of all 251 audited declarations. The two default build targets are `ProjectiveMomentLifting` and `Audit`.

## Paper result ↔ Lean declaration and file

| Paper result | Lean declaration | File and line |
|---|---|---|
| Atomic / exact costs | `ProjectiveMomentLifting.Atomic.exact_costs` | [Atomic.lean:303](ProjectiveMomentLifting/Atomic.lean#L303) |
| Atomic / marginal identity | `ProjectiveMomentLifting.Atomic.marginal_identity` | [Atomic.lean:182](ProjectiveMomentLifting/Atomic.lean#L182) |
| Beta / grouped marginal | `ProjectiveMomentLifting.Beta.grouped_marginal` | [Beta.lean:287](ProjectiveMomentLifting/Beta.lean#L287) |
| Beta / kernel moments | `ProjectiveMomentLifting.Beta.kernel_moments` | [Beta.lean:239](ProjectiveMomentLifting/Beta.lean#L239) |
| Borel / law kernel | `ProjectiveMomentLifting.Borel.law_kernel` | [Borel.lean:143](ProjectiveMomentLifting/Borel.lean#L143) |
| Budget / forty eighty | `ProjectiveMomentLifting.Budget.forty_eighty` | [Budget.lean:489](ProjectiveMomentLifting/Budget.lean#L489) |
| Completion / list completion | `ProjectiveMomentLifting.Completion.list_completion` | [Completion.lean:292](ProjectiveMomentLifting/Completion.lean#L292) |
| Completion / stabilizer row | `ProjectiveMomentLifting.Completion.stabilizer_row` | [Completion.lean:315](ProjectiveMomentLifting/Completion.lean#L315) |
| CountableLift / grouped regular | `ProjectiveMomentLifting.CountableLift.grouped_regular` | [CountableLift.lean:59](ProjectiveMomentLifting/CountableLift.lean#L59) |
| CountableLift / countable additivity | `ProjectiveMomentLifting.CountableLift.countable_additivity` | [CountableLift.lean:124](ProjectiveMomentLifting/CountableLift.lean#L124) |
| Density / real seven | `ProjectiveMomentLifting.Density.real_seven` | [Density.lean:366](ProjectiveMomentLifting/Density.lean#L366) |
| Density / complex nine | `ProjectiveMomentLifting.Density.complex_nine` | [Density.lean:373](ProjectiveMomentLifting/Density.lean#L373) |
| Discretization / joint | `ProjectiveMomentLifting.Discretization.joint` | [Discretization.lean:63](ProjectiveMomentLifting/Discretization.lean#L63) |
| Duality / quotient duality | `ProjectiveMomentLifting.Duality.quotient_duality` | [Duality.lean:78](ProjectiveMomentLifting/Duality.lean#L78) |
| Exceptional / quotient | `ProjectiveMomentLifting.Exceptional.quotient` | [Exceptional.lean:73](ProjectiveMomentLifting/Exceptional.lean#L73) |
| Extrema / gamma lower | `ProjectiveMomentLifting.Extrema.gamma_lower` | [Extrema.lean:26](ProjectiveMomentLifting/Extrema.lean#L26) |
| Extrema / quotient lower | `ProjectiveMomentLifting.Extrema.quotient_lower` | [Extrema.lean:13](ProjectiveMomentLifting/Extrema.lean#L13) |
| Finite / grouped quotient | `ProjectiveMomentLifting.Finite.grouped_quotient` | [Finite.lean:187](ProjectiveMomentLifting/Finite.lean#L187) |
| Finite / real three | `ProjectiveMomentLifting.Finite.real_three` | [Finite.lean:195](ProjectiveMomentLifting/Finite.lean#L195) |
| Grouped / cancellation | `ProjectiveMomentLifting.Grouped.Marginals.cancellation` | [Grouped.lean:247](ProjectiveMomentLifting/Grouped.lean#L247) |
| Grouped / cancellation | `ProjectiveMomentLifting.Grouped.Patch.cancellation` | [Grouped.lean:317](ProjectiveMomentLifting/Grouped.lean#L317) |
| Grouped / quotient four | `ProjectiveMomentLifting.Grouped.Marginals.quotient_four` | [Grouped.lean:283](ProjectiveMomentLifting/Grouped.lean#L283) |
| Grouped / quotient four | `ProjectiveMomentLifting.Grouped.Patch.quotient_four` | [Grouped.lean:346](ProjectiveMomentLifting/Grouped.lean#L346) |
| Grouped / right inverse | `ProjectiveMomentLifting.Grouped.Split.right_inverse` | [Grouped.lean:155](ProjectiveMomentLifting/Grouped.lean#L155) |
| Grouped / linear selection | `ProjectiveMomentLifting.Grouped.Marginals.linear_selection` | [Grouped.lean:287](ProjectiveMomentLifting/Grouped.lean#L287) |
| Grouped / parseval linear | `ProjectiveMomentLifting.Grouped.Marginals.parseval_linear` | [Grouped.lean:412](ProjectiveMomentLifting/Grouped.lean#L412) |
| Kernels / right inverse | `ProjectiveMomentLifting.Kernels.Orbit.right_inverse` | [Kernels.lean:160](ProjectiveMomentLifting/Kernels.lean#L160) |
| Latitude / exceptional density | `ProjectiveMomentLifting.Latitude.exceptional_density` | [Latitude.lean:47](ProjectiveMomentLifting/Latitude.lean#L47) |
| LinearBounds / sharp dimension bounds | `ProjectiveMomentLifting.LinearBounds.sharp_dimension_bounds` | [LinearBounds.lean:34](ProjectiveMomentLifting/LinearBounds.lean#L34) |
| Matching / exact complex | `ProjectiveMomentLifting.Matching.exact_complex` | [Matching.lean:61](ProjectiveMomentLifting/Matching.lean#L61) |
| Matching / exact real | `ProjectiveMomentLifting.Matching.exact_real` | [Matching.lean:64](ProjectiveMomentLifting/Matching.lean#L64) |
| Orthant / moments | `ProjectiveMomentLifting.Orthant.moments` | [Orthant.lean:326](ProjectiveMomentLifting/Orthant.lean#L326) |
| Parseval / exact offset | `ProjectiveMomentLifting.Parseval.Slice.Tests.exact_offset` | [Parseval.lean:508](ProjectiveMomentLifting/Parseval.lean#L508) |
| Parseval / gamma cost | `ProjectiveMomentLifting.Parseval.Slice.Tests.gamma_cost` | [Parseval.lean:504](ProjectiveMomentLifting/Parseval.lean#L504) |
| Parseval / ratios equal | `ProjectiveMomentLifting.Parseval.Slice.Tests.ratios_equal` | [Parseval.lean:470](ProjectiveMomentLifting/Parseval.lean#L470) |
| Parseval / signed offset | `ProjectiveMomentLifting.Parseval.Slice.Tests.signed_offset` | [Parseval.lean:512](ProjectiveMomentLifting/Parseval.lean#L512) |
| Positive / pinned frames | `ProjectiveMomentLifting.Positive.pinned_frames` | [Positive.lean:189](ProjectiveMomentLifting/Positive.lean#L189) |
| Positive / common projection | `ProjectiveMomentLifting.Positive.common_projection` | [Positive.lean:215](ProjectiveMomentLifting/Positive.lean#L215) |
| Quotient / real lower | `ProjectiveMomentLifting.Quotient.real_lower` | [Quotient.lean:298](ProjectiveMomentLifting/Quotient.lean#L298) |
| Quotient / complex lower | `ProjectiveMomentLifting.Quotient.complex_lower` | [Quotient.lean:301](ProjectiveMomentLifting/Quotient.lean#L301) |
| Quotient / quotient infimum | `ProjectiveMomentLifting.Quotient.quotient_infimum` | [Quotient.lean:317](ProjectiveMomentLifting/Quotient.lean#L317) |
| Repeated / fine bound | `ProjectiveMomentLifting.Repeated.fine_bound` | [Repeated.lean:45](ProjectiveMomentLifting/Repeated.lean#L45) |
| Repeated / projection with reserve | `ProjectiveMomentLifting.Repeated.projection_with_reserve` | [Repeated.lean:430](ProjectiveMomentLifting/Repeated.lean#L430) |
| Representation / sphere representation | `ProjectiveMomentLifting.Representation.sphere_representation` | [Representation.lean:126](ProjectiveMomentLifting/Representation.lean#L126) |
| Restriction / complete iff dense | `ProjectiveMomentLifting.Restriction.complete_iff_dense` | [Restriction.lean:41](ProjectiveMomentLifting/Restriction.lean#L41) |
| Selection / grouped | `ProjectiveMomentLifting.Selection.grouped` | [Selection.lean:59](ProjectiveMomentLifting/Selection.lean#L59) |
| Selection / exceptional | `ProjectiveMomentLifting.Selection.exceptional` | [Selection.lean:68](ProjectiveMomentLifting/Selection.lean#L68) |
| SequenceSpace / seven | `ProjectiveMomentLifting.SequenceSpace.seven` | [SequenceSpace.lean:49](ProjectiveMomentLifting/SequenceSpace.lean#L49) |
| SequenceSpace / nine | `ProjectiveMomentLifting.SequenceSpace.nine` | [SequenceSpace.lean:56](ProjectiveMomentLifting/SequenceSpace.lean#L56) |
| Simplex / fixed ratio | `ProjectiveMomentLifting.Simplex.fixed_ratio` | [Simplex.lean:354](ProjectiveMomentLifting/Simplex.lean#L354) |
| Simplex / vertex parseval | `ProjectiveMomentLifting.Simplex.vertex_parseval` | [Simplex.lean:310](ProjectiveMomentLifting/Simplex.lean#L310) |
| Simplex / ray injective | `ProjectiveMomentLifting.Simplex.ray_injective` | [Simplex.lean:386](ProjectiveMomentLifting/Simplex.lean#L386) |
| Sphere / real density | `ProjectiveMomentLifting.Sphere.real_density` | [Sphere.lean:118](ProjectiveMomentLifting/Sphere.lean#L118) |
| Sphere / complex density | `ProjectiveMomentLifting.Sphere.complex_density` | [Sphere.lean:127](ProjectiveMomentLifting/Sphere.lean#L127) |
| Tail / exceptional integral | `ProjectiveMomentLifting.Tail.exceptional_integral` | [Tail.lean:116](ProjectiveMomentLifting/Tail.lean#L116) |
| Transfer / normal | `ProjectiveMomentLifting.Transfer.normal` | [Transfer.lean:129](ProjectiveMomentLifting/Transfer.lean#L129) |
| Transport / full transport | `ProjectiveMomentLifting.Transport.full_transport` | [Transport.lean:273](ProjectiveMomentLifting/Transport.lean#L273) |
| Transport / lower of certificate | `ProjectiveMomentLifting.Transport.lower_of_certificate` | [Transport.lean:383](ProjectiveMomentLifting/Transport.lean#L383) |
| Triangles / Delta exact | `ProjectiveMomentLifting.Triangles.Delta_exact` | [Triangles.lean:562](ProjectiveMomentLifting/Triangles.lean#L562) |
| Triangles / measure lower | `ProjectiveMomentLifting.Triangles.measure_lower` | [Triangles.lean:588](ProjectiveMomentLifting/Triangles.lean#L588) |
| Variation / tv eq partition sup | `ProjectiveMomentLifting.Variation.tv_eq_partition_sup` | [Variation.lean:129](ProjectiveMomentLifting/Variation.lean#L129) |
| GammaRatio / joint | `ProjectiveMomentLifting.GammaRatio.joint` | [GammaRatio.lean:189](ProjectiveMomentLifting/GammaRatio.lean#L189) |
| GammaRatio / invariant | `ProjectiveMomentLifting.GammaRatio.invariant` | [GammaRatio.lean:487](ProjectiveMomentLifting/GammaRatio.lean#L487) |
| Dirichlet / grouped | `ProjectiveMomentLifting.Dirichlet.grouped` | [Dirichlet.lean:223](ProjectiveMomentLifting/Dirichlet.lean#L223) |
| Dirichlet / marginal | `ProjectiveMomentLifting.Dirichlet.marginal` | [Dirichlet.lean:144](ProjectiveMomentLifting/Dirichlet.lean#L144) |
| Dirichlet / joint | `ProjectiveMomentLifting.Dirichlet.joint` | [Dirichlet.lean:333](ProjectiveMomentLifting/Dirichlet.lean#L333) |
| Dirichlet / two sizes | `ProjectiveMomentLifting.Dirichlet.two_sizes` | [Dirichlet.lean:557](ProjectiveMomentLifting/Dirichlet.lean#L557) |
| Dirichlet / sphere marginal | `ProjectiveMomentLifting.Dirichlet.sphere_marginal` | [Dirichlet.lean:696](ProjectiveMomentLifting/Dirichlet.lean#L696) |
| Haar / disintegrate | `ProjectiveMomentLifting.Haar.disintegrate` | [Haar.lean:288](ProjectiveMomentLifting/Haar.lean#L288) |
| Haar / direction law | `ProjectiveMomentLifting.Haar.direction_law` | [Haar.lean:398](ProjectiveMomentLifting/Haar.lean#L398) |
| OrbitLaw / finite grouping | `ProjectiveMomentLifting.OrbitLaw.finite_grouping` | [OrbitLaw.lean:820](ProjectiveMomentLifting/OrbitLaw.lean#L820) |
| OrbitLaw / real geometries | `ProjectiveMomentLifting.OrbitLaw.real_geometries` | [OrbitLaw.lean:806](ProjectiveMomentLifting/OrbitLaw.lean#L806) |
| OrbitLaw / complex geometries | `ProjectiveMomentLifting.OrbitLaw.complex_geometries` | [OrbitLaw.lean:810](ProjectiveMomentLifting/OrbitLaw.lean#L810) |
| OrbitLaw / latitude disintegration | `ProjectiveMomentLifting.OrbitLaw.latitude_disintegration` | [OrbitLaw.lean:990](ProjectiveMomentLifting/OrbitLaw.lean#L990) |
| OrbitLaw / frame kernel | `ProjectiveMomentLifting.OrbitLaw.frame_kernel` | [OrbitLaw.lean:1067](ProjectiveMomentLifting/OrbitLaw.lean#L1067) |
| OrbitLaw / column law | `ProjectiveMomentLifting.OrbitLaw.column_law` | [OrbitLaw.lean:1135](ProjectiveMomentLifting/OrbitLaw.lean#L1135) |
| GroupedBasis / real quotient | `ProjectiveMomentLifting.GroupedBasis.real_quotient` | [GroupedBasis.lean:134](ProjectiveMomentLifting/GroupedBasis.lean#L134) |
| GroupedBasis / complex quotient | `ProjectiveMomentLifting.GroupedBasis.complex_quotient` | [GroupedBasis.lean:139](ProjectiveMomentLifting/GroupedBasis.lean#L139) |
| Measured / weighted mean | `ProjectiveMomentLifting.Measured.Iso.weighted_mean` | [Measured.lean:48](ProjectiveMomentLifting/Measured.lean#L48) |
| Realized / package | `ProjectiveMomentLifting.Realized.package` | [Realized.lean:340](ProjectiveMomentLifting/Realized.lean#L340) |
| Coordinates / frame package | `ProjectiveMomentLifting.Coordinates.frame_package` | [Coordinates.lean:151](ProjectiveMomentLifting/Coordinates.lean#L151) |
| Families / frame linear | `ProjectiveMomentLifting.Families.frame_linear` | [Families.lean:72](ProjectiveMomentLifting/Families.lean#L72) |
| Pointwise / unpinned | `ProjectiveMomentLifting.Pointwise.unpinned` | [Pointwise.lean:59](ProjectiveMomentLifting/Pointwise.lean#L59) |
| Concrete / exact anchor | `ProjectiveMomentLifting.Concrete.exact_anchor` | [Concrete.lean:140](ProjectiveMomentLifting/Concrete.lean#L140) |
| Concrete / parseval linear | `ProjectiveMomentLifting.Concrete.parseval_linear` | [Concrete.lean:147](ProjectiveMomentLifting/Concrete.lean#L147) |
| Peaks / exact error | `ProjectiveMomentLifting.Peaks.exact_error` | [Peaks.lean:232](ProjectiveMomentLifting/Peaks.lean#L232) |
| SharpDensity / sequence optimal | `ProjectiveMomentLifting.SharpDensity.sequence_optimal` | [SharpDensity.lean:1038](ProjectiveMomentLifting/SharpDensity.lean#L1038) |
| SharpDensity / sequence endpoint | `ProjectiveMomentLifting.SharpDensity.sequence_endpoint` | [SharpDensity.lean:1024](ProjectiveMomentLifting/SharpDensity.lean#L1024) |
| SharpDensity / real optimal | `ProjectiveMomentLifting.SharpDensity.real_optimal` | [SharpDensity.lean:964](ProjectiveMomentLifting/SharpDensity.lean#L964) |
| SharpDensity / complex optimal | `ProjectiveMomentLifting.SharpDensity.complex_optimal` | [SharpDensity.lean:965](ProjectiveMomentLifting/SharpDensity.lean#L965) |
| Slopes / quotient two | `ProjectiveMomentLifting.Slopes.quotient_two` | [Slopes.lean:234](ProjectiveMomentLifting/Slopes.lean#L234) |
| TrineBounds / quotient three | `ProjectiveMomentLifting.TrineBounds.quotient_three` | [TrineBounds.lean:731](ProjectiveMomentLifting/TrineBounds.lean#L731) |
| TrineBounds / projectiveCost lower | `ProjectiveMomentLifting.TrineBounds.projectiveCost_lower` | [TrineBounds.lean:965](ProjectiveMomentLifting/TrineBounds.lean#L965) |
| Blocks / five kernel | `ProjectiveMomentLifting.Blocks.five_kernel` | [Blocks.lean:211](ProjectiveMomentLifting/Blocks.lean#L211) |
| Blocks / complex kernel | `ProjectiveMomentLifting.Blocks.complex_kernel` | [Blocks.lean:265](ProjectiveMomentLifting/Blocks.lean#L265) |
| DimensionBounds / unitary triangle upper | `ProjectiveMomentLifting.DimensionBounds.unitary_triangle_upper` | [DimensionBounds.lean:780](ProjectiveMomentLifting/DimensionBounds.lean#L780) |
| Tetrahedron / no common | `ProjectiveMomentLifting.Tetrahedron.no_common` | [Tetrahedron.lean:191](ProjectiveMomentLifting/Tetrahedron.lean#L191) |
| TetraTest / exact ratio | `ProjectiveMomentLifting.TetraTest.exact_ratio` | [TetraTest.lean:726](ProjectiveMomentLifting/TetraTest.lean#L726) |
| TetraTest / real lower | `ProjectiveMomentLifting.TetraTest.real_lower` | [TetraTest.lean:738](ProjectiveMomentLifting/TetraTest.lean#L738) |
| TetraTest / complex lower | `ProjectiveMomentLifting.TetraTest.complex_lower` | [TetraTest.lean:739](ProjectiveMomentLifting/TetraTest.lean#L739) |
| Rates / compression rate | `ProjectiveMomentLifting.Rates.compression_rate` | [Rates.lean:99](ProjectiveMomentLifting/Rates.lean#L99) |
| Empirical / pairing | `ProjectiveMomentLifting.Empirical.pairing` | [Empirical.lean:140](ProjectiveMomentLifting/Empirical.lean#L140) |
| HighOrder / inversion | `ProjectiveMomentLifting.HighOrder.inversion` | [HighOrder.lean:21](ProjectiveMomentLifting/HighOrder.lean#L21) |
| HighOrder / parseval rate | `ProjectiveMomentLifting.HighOrder.parseval_rate` | [HighOrder.lean:200](ProjectiveMomentLifting/HighOrder.lean#L200) |
| HighOrder / parseval limit | `ProjectiveMomentLifting.HighOrder.parseval_limit` | [HighOrder.lean:225](ProjectiveMomentLifting/HighOrder.lean#L225) |
| Intervals / real interval | `ProjectiveMomentLifting.Intervals.real_interval` | [Intervals.lean:62](ProjectiveMomentLifting/Intervals.lean#L62) |
| Intervals / complex three | `ProjectiveMomentLifting.Intervals.complex_three` | [Intervals.lean:67](ProjectiveMomentLifting/Intervals.lean#L67) |
| Intervals / asymptotic | `ProjectiveMomentLifting.Intervals.asymptotic` | [Intervals.lean:124](ProjectiveMomentLifting/Intervals.lean#L124) |
| Reflection / real three | `ProjectiveMomentLifting.Reflection.real_three` | [Reflection.lean:121](ProjectiveMomentLifting/Reflection.lean#L121) |
| Compensation / basis bound | `ProjectiveMomentLifting.Compensation.basis_bound` | [Compensation.lean:139](ProjectiveMomentLifting/Compensation.lean#L139) |
| Compensation / two hits | `ProjectiveMomentLifting.Compensation.two_hits` | [Compensation.lean:108](ProjectiveMomentLifting/Compensation.lean#L108) |
| ComplexSeeds / complex interval | `ProjectiveMomentLifting.ComplexSeeds.complex_interval` | [ComplexSeeds.lean:3159](ProjectiveMomentLifting/ComplexSeeds.lean#L3159) |
| CubicRoot / degree | `ProjectiveMomentLifting.SeedField.degree` | [CubicRoot.lean:89](ProjectiveMomentLifting/CubicRoot.lean#L89) |
| Curves / C0 swap | `ProjectiveMomentLifting.Curves.C0_swap` | [Curves.lean:322](ProjectiveMomentLifting/Curves.lean#L322) |
| Curves / C0 partner | `ProjectiveMomentLifting.Curves.C0_partner` | [Curves.lean:380](ProjectiveMomentLifting/Curves.lean#L380) |
| Curves / measurable G | `ProjectiveMomentLifting.Curves.measurable_G` | [Curves.lean:455](ProjectiveMomentLifting/Curves.lean#L455) |
| ExactLift / complex lift | `ProjectiveMomentLifting.ExactLift.complex_lift` | [ExactLift.lean:118](ProjectiveMomentLifting/ExactLift.lean#L118) |
| ExactLift / projectiveCost upper | `ProjectiveMomentLifting.ExactLift.projectiveCost_upper` | [ExactLift.lean:130](ProjectiveMomentLifting/ExactLift.lean#L130) |
| GammaBounds / fix target | `ProjectiveMomentLifting.GammaBounds.fix_target` | [GammaBounds.lean:90](ProjectiveMomentLifting/GammaBounds.lean#L90) |
| GammaBounds / grouped gamma | `ProjectiveMomentLifting.GammaBounds.grouped_gamma` | [GammaBounds.lean:124](ProjectiveMomentLifting/GammaBounds.lean#L124) |
| HitFrame / frame bound | `ProjectiveMomentLifting.HitFrame.frame_bound` | [HitFrame.lean:360](ProjectiveMomentLifting/HitFrame.lean#L360) |
| JointBound / finiteBound | `ProjectiveMomentLifting.JointBound.finiteBound` | [JointBound.lean:510](ProjectiveMomentLifting/JointBound.lean#L510) |
| JointBound / projectiveBound | `ProjectiveMomentLifting.JointBound.projectiveBound` | [JointBound.lean:423](ProjectiveMomentLifting/JointBound.lean#L423) |
| ListLaws / block mean | `ProjectiveMomentLifting.ListLaws.block_mean` | [ListLaws.lean:75](ProjectiveMomentLifting/ListLaws.lean#L75) |
| ListLaws / groups mean | `ProjectiveMomentLifting.ListLaws.groups_mean` | [ListLaws.lean:100](ProjectiveMomentLifting/ListLaws.lean#L100) |
| NewBlocks / all blocks | `ProjectiveMomentLifting.NewBlocks.all_blocks` | [NewBlocks.lean:140](ProjectiveMomentLifting/NewBlocks.lean#L140) |
| OrbitChecks / arithmetic49 | `ProjectiveMomentLifting.Orbit.arithmetic49` | [OrbitChecks.lean:7](ProjectiveMomentLifting/OrbitChecks.lean#L7) |
| OrbitChecks / arithmetic76 | `ProjectiveMomentLifting.Orbit.arithmetic76` | [OrbitChecks.lean:16](ProjectiveMomentLifting/OrbitChecks.lean#L16) |
| OrbitTable49 / covered49 | `ProjectiveMomentLifting.Orbit.covered49` | [OrbitTable49.lean:277](ProjectiveMomentLifting/OrbitTable49.lean#L277) |
| OrbitTable76 / covered76 | `ProjectiveMomentLifting.Orbit.covered76` | [OrbitTable76.lean:415](ProjectiveMomentLifting/OrbitTable76.lean#L415) |
| OrbitTableCover / enumerate | `ProjectiveMomentLifting.Orbit.Arithmetic.enumerate` | [OrbitTableCover.lean:7](ProjectiveMomentLifting/OrbitTableCover.lean#L7) |
| OrbitTableExclude / opposite | `ProjectiveMomentLifting.Orbit.Arithmetic.opposite` | [OrbitTableExclude.lean:47](ProjectiveMomentLifting/OrbitTableExclude.lean#L47) |
| OrbitTableExclude / partner | `ProjectiveMomentLifting.Orbit.Arithmetic.partner` | [OrbitTableExclude.lean:66](ProjectiveMomentLifting/OrbitTableExclude.lean#L66) |
| OrbitTablePrime / prime49 | `ProjectiveMomentLifting.Orbit.prime49` | [OrbitTablePrime.lean:36](ProjectiveMomentLifting/OrbitTablePrime.lean#L36) |
| OrbitTablePrime / prime76 | `ProjectiveMomentLifting.Orbit.prime76` | [OrbitTablePrime.lean:51](ProjectiveMomentLifting/OrbitTablePrime.lean#L51) |
| PhaseLift / frame law | `ProjectiveMomentLifting.PhaseLift.frame_law` | [PhaseLift.lean:110](ProjectiveMomentLifting/PhaseLift.lean#L110) |
| ProjectiveModel / mixture sum | `ProjectiveMomentLifting.ProjectiveModel.mixture_sum` | [ProjectiveModel.lean:184](ProjectiveMomentLifting/ProjectiveModel.lean#L184) |
| RealIntegral / errorBound | `ProjectiveMomentLifting.RealIntegral.errorBound` | [RealIntegral.lean:249](ProjectiveMomentLifting/RealIntegral.lean#L249) |
| RealSeeds / seeds | `ProjectiveMomentLifting.RealSeeds.seeds` | [RealSeeds.lean:3740](ProjectiveMomentLifting/RealSeeds.lean#L3740) |
| RealSeeds / real quotient | `ProjectiveMomentLifting.RealSeeds.real_quotient` | [RealSeeds.lean:3761](ProjectiveMomentLifting/RealSeeds.lean#L3761) |
| Residues / exclusions | `ProjectiveMomentLifting.Residues.exclusions` | [Residues.lean:170](ProjectiveMomentLifting/Residues.lean#L170) |
| SeedDegree / second | `ProjectiveMomentLifting.SeedField.second` | [SeedDegree.lean:137](ProjectiveMomentLifting/SeedDegree.lean#L137) |
| SeedGraph / specialization | `ProjectiveMomentLifting.SeedGraph.specialization` | [SeedGraph.lean:110](ProjectiveMomentLifting/SeedGraph.lean#L110) |
| Simultaneous / simultaneous | `ProjectiveMomentLifting.ProjectiveModel.simultaneous` | [Simultaneous.lean:110](ProjectiveMomentLifting/Simultaneous.lean#L110) |
| Simultaneous / right inverse | `ProjectiveMomentLifting.ProjectiveModel.right_inverse` | [Simultaneous.lean:105](ProjectiveMomentLifting/Simultaneous.lean#L105) |
| Specialization / exists valuation over | `ProjectiveMomentLifting.Residues.exists_valuation_over` | [Specialization.lean:147](ProjectiveMomentLifting/Specialization.lean#L147) |
| TrineLift / quotient real | `ProjectiveMomentLifting.TrineLift.quotient_real` | [TrineLift.lean:439](ProjectiveMomentLifting/TrineLift.lean#L439) |
| TrineLift / quotient complex | `ProjectiveMomentLifting.TrineLift.quotient_complex` | [TrineLift.lean:442](ProjectiveMomentLifting/TrineLift.lean#L442) |
| TrineLift / transport | `ProjectiveMomentLifting.TrineLift.transport` | [TrineLift.lean:445](ProjectiveMomentLifting/TrineLift.lean#L445) |
| ValuationBridge / mem of square mem | `ProjectiveMomentLifting.Residues.mem_of_square_mem` | [ValuationBridge.lean:19](ProjectiveMomentLifting/ValuationBridge.lean#L19) |
| DoubleTriangle / independence | `ProjectiveMomentLifting.DoubleTriangle.independence` | [DoubleTriangle.lean:15](ProjectiveMomentLifting/DoubleTriangle.lean#L15) |
| DoubleTriangle / reduction | `ProjectiveMomentLifting.DoubleTriangle.reduction` | [DoubleTriangle.lean:20](ProjectiveMomentLifting/DoubleTriangle.lean#L20) |
| DoubleTriangle / no conflicts | `ProjectiveMomentLifting.DoubleTriangle.no_conflicts` | [DoubleTriangle.lean:26](ProjectiveMomentLifting/DoubleTriangle.lean#L26) |
| DoubleTriangle / real quotient | `ProjectiveMomentLifting.DoubleTriangle.real_quotient` | [DoubleTriangle.lean:31](ProjectiveMomentLifting/DoubleTriangle.lean#L31) |
| DoubleTriangle / complex quotient | `ProjectiveMomentLifting.DoubleTriangle.complex_quotient` | [DoubleTriangle.lean:34](ProjectiveMomentLifting/DoubleTriangle.lean#L34) |
| DoubleTriangle / real lower | `ProjectiveMomentLifting.DoubleTriangle.real_lower` | [DoubleTriangle.lean:37](ProjectiveMomentLifting/DoubleTriangle.lean#L37) |
| DoubleTriangle / complex exact | `ProjectiveMomentLifting.DoubleTriangle.complex_exact` | [DoubleTriangle.lean:40](ProjectiveMomentLifting/DoubleTriangle.lean#L40) |
| Growth / finite | `ProjectiveMomentLifting.Growth.finite` | [Growth.lean:16](ProjectiveMomentLifting/Growth.lean#L16) |
| Growth / asymptotic | `ProjectiveMomentLifting.Growth.asymptotic` | [Growth.lean:39](ProjectiveMomentLifting/Growth.lean#L39) |
| Growth / random lists | `ProjectiveMomentLifting.Growth.random_lists` | [Growth.lean:46](ProjectiveMomentLifting/Growth.lean#L46) |
| Specialization / exists place of roots | `ProjectiveMomentLifting.Residues.exists_place_of_roots` | [Specialization.lean:207](ProjectiveMomentLifting/Specialization.lean#L207) |
| RealIntegral / sectorBound | `ProjectiveMomentLifting.RealIntegral.sectorBound` | [RealIntegral.lean:453](ProjectiveMomentLifting/RealIntegral.lean#L453) |
| RealIntegral / legendre decay | `ProjectiveMomentLifting.RealIntegral.legendre_decay` | [RealIntegral.lean:67](ProjectiveMomentLifting/RealIntegral.lean#L67) |
| ComplexSeeds / complex quotient | `ProjectiveMomentLifting.ComplexSeeds.complex_quotient` | [ComplexSeeds.lean:3163](ProjectiveMomentLifting/ComplexSeeds.lean#L3163) |
| CompressionLimit / quotient | `ProjectiveMomentLifting.Sampling.quotient` | [CompressionLimit.lean:57](ProjectiveMomentLifting/CompressionLimit.lean#L57) |
| CompressionLimit / real limit | `ProjectiveMomentLifting.Sampling.real_limit` | [CompressionLimit.lean:67](ProjectiveMomentLifting/CompressionLimit.lean#L67) |
| CompressionLimit / complex limit | `ProjectiveMomentLifting.Sampling.complex_limit` | [CompressionLimit.lean:71](ProjectiveMomentLifting/CompressionLimit.lean#L71) |
| CompressionRates / convergence | `ProjectiveMomentLifting.Sampling.convergence` | [CompressionRates.lean:27](ProjectiveMomentLifting/CompressionRates.lean#L27) |
| CompressionRates / logarithmic | `ProjectiveMomentLifting.Sampling.logarithmic` | [CompressionRates.lean:47](ProjectiveMomentLifting/CompressionRates.lean#L47) |
| PlaneFourth / fourthWave | `ProjectiveMomentLifting.PlaneMoments.fourthWave` | [PlaneFourth.lean:13](ProjectiveMomentLifting/PlaneFourth.lean#L13) |
| HigherLift / real growth | `ProjectiveMomentLifting.HigherLift.real_growth` | [HigherLift.lean:19](ProjectiveMomentLifting/HigherLift.lean#L19) |
| HigherLift / complex growth | `ProjectiveMomentLifting.HigherLift.complex_growth` | [HigherLift.lean:22](ProjectiveMomentLifting/HigherLift.lean#L22) |
| HigherLift / real gamma | `ProjectiveMomentLifting.HigherLift.real_gamma` | [HigherLift.lean:25](ProjectiveMomentLifting/HigherLift.lean#L25) |
| HigherLift / complex gamma | `ProjectiveMomentLifting.HigherLift.complex_gamma` | [HigherLift.lean:29](ProjectiveMomentLifting/HigherLift.lean#L29) |
| HigherLift / real rate | `ProjectiveMomentLifting.HigherLift.real_rate` | [HigherLift.lean:33](ProjectiveMomentLifting/HigherLift.lean#L33) |
| HigherLift / complex rate | `ProjectiveMomentLifting.HigherLift.complex_rate` | [HigherLift.lean:38](ProjectiveMomentLifting/HigherLift.lean#L38) |
| HigherLift / real anchor | `ProjectiveMomentLifting.HigherLift.real_anchor` | [HigherLift.lean:57](ProjectiveMomentLifting/HigherLift.lean#L57) |
| HigherLift / complex anchor | `ProjectiveMomentLifting.HigherLift.complex_anchor` | [HigherLift.lean:77](ProjectiveMomentLifting/HigherLift.lean#L77) |
| Identification / identification | `ProjectiveMomentLifting.Prices.identification` | [Identification.lean:84](ProjectiveMomentLifting/Identification.lean#L84) |
| AnchorIdentity / real anchor | `ProjectiveMomentLifting.ProjectiveCost.real_anchor` | [AnchorIdentity.lean:41](ProjectiveMomentLifting/AnchorIdentity.lean#L41) |
| AnchorIdentity / complex anchor | `ProjectiveMomentLifting.ProjectiveCost.complex_anchor` | [AnchorIdentity.lean:45](ProjectiveMomentLifting/AnchorIdentity.lean#L45) |
| RealAnchor / finite | `ProjectiveMomentLifting.RealAnchor.finite` | [RealAnchor.lean:128](ProjectiveMomentLifting/RealAnchor.lean#L128) |
| PolarCoordinates / polarLaw | `ProjectiveMomentLifting.JointBound.polarLaw` | [PolarCoordinates.lean:135](ProjectiveMomentLifting/PolarCoordinates.lean#L135) |
| GramIdentity / radialIdentity | `ProjectiveMomentLifting.JointBound.radialIdentity` | [GramIdentity.lean:152](ProjectiveMomentLifting/GramIdentity.lean#L152) |
| RealTestMoment / testLists | `ProjectiveMomentLifting.JointBound.testLists` | [RealTestMoment.lean:144](ProjectiveMomentLifting/RealTestMoment.lean#L144) |
| RealCeiling / energy | `ProjectiveMomentLifting.JointBound.energy` | [RealCeiling.lean:13](ProjectiveMomentLifting/RealCeiling.lean#L13) |
| RealCeiling / dualBridge | `ProjectiveMomentLifting.JointBound.dualBridge` | [RealCeiling.lean:35](ProjectiveMomentLifting/RealCeiling.lean#L35) |
| RealCeiling / real ceiling | `ProjectiveMomentLifting.JointBound.real_ceiling` | [RealCeiling.lean:54](ProjectiveMomentLifting/RealCeiling.lean#L54) |
| ModalIdentity / spectrum | `ProjectiveMomentLifting.JointBound.spectrum` | [ModalIdentity.lean:59](ProjectiveMomentLifting/ModalIdentity.lean#L59) |
| ModalIdentity / real transport | `ProjectiveMomentLifting.JointBound.real_transport` | [ModalIdentity.lean:68](ProjectiveMomentLifting/ModalIdentity.lean#L68) |
| LowSelection / simultaneous | `ProjectiveMomentLifting.LowSelection.simultaneous` | [LowSelection.lean:78](ProjectiveMomentLifting/LowSelection.lean#L78) |
| LowSelection / right inverse | `ProjectiveMomentLifting.LowSelection.right_inverse` | [LowSelection.lean:73](ProjectiveMomentLifting/LowSelection.lean#L73) |
| CompressionRates / interval | `ProjectiveMomentLifting.Sampling.interval` | [CompressionRates.lean:18](ProjectiveMomentLifting/CompressionRates.lean#L18) |
| HigherLiftRemainder / remainder lift | `ProjectiveMomentLifting.HigherLift.remainder_lift` | [HigherLiftRemainder.lean:121](ProjectiveMomentLifting/HigherLiftRemainder.lean#L121) |
| ProjectiveCost / real | `ProjectiveMomentLifting.ProjectiveCost.real` | [ProjectiveCost.lean:64](ProjectiveMomentLifting/ProjectiveCost.lean#L64) |
| ProjectiveCost / complex | `ProjectiveMomentLifting.ProjectiveCost.complex` | [ProjectiveCost.lean:54](ProjectiveMomentLifting/ProjectiveCost.lean#L54) |
| Weighted / counting | `ProjectiveMomentLifting.Weighted.counting` | [WeightedCounting.lean:57](ProjectiveMomentLifting/WeightedCounting.lean#L57) |
| Weighted / variance | `ProjectiveMomentLifting.Weighted.variance` | [Weighted.lean:33](ProjectiveMomentLifting/Weighted.lean#L33) |
| Discount / fit | `ProjectiveMomentLifting.Discount.fit` | [Discount.lean:9](ProjectiveMomentLifting/Discount.lean#L9) |
| Discount / real quotient | `ProjectiveMomentLifting.Discount.real_quotient` | [Discount.lean:19](ProjectiveMomentLifting/Discount.lean#L19) |
| Discount / real quotient lt | `ProjectiveMomentLifting.Discount.real_quotient_lt` | [Discount.lean:22](ProjectiveMomentLifting/Discount.lean#L22) |
| Discount / u lt | `ProjectiveMomentLifting.Discount.u_lt` | [DiscountEstimate.lean:12](ProjectiveMomentLifting/DiscountEstimate.lean#L12) |
| Axis / peel | `ProjectiveMomentLifting.Axis.peel` | [AxisPeel.lean:54](ProjectiveMomentLifting/AxisPeel.lean#L54) |
| Block / packingThree eq | `ProjectiveMomentLifting.Block.packingThree_eq` | [BlockFamilies.lean:99](ProjectiveMomentLifting/BlockFamilies.lean#L99) |
| Block / real estimate | `ProjectiveMomentLifting.Block.real_estimate` | [BlockEstimate.lean:61](ProjectiveMomentLifting/BlockEstimate.lean#L61) |
| Block / complex estimate | `ProjectiveMomentLifting.Block.complex_estimate` | [BlockEstimate.lean:71](ProjectiveMomentLifting/BlockEstimate.lean#L71) |
| Equal / fresh | `ProjectiveMomentLifting.Equal.fresh` | [EqualRays.lean:52](ProjectiveMomentLifting/EqualRays.lean#L52) |
| Equal / correction | `ProjectiveMomentLifting.Equal.correction` | [EqualCorrection.lean:70](ProjectiveMomentLifting/EqualCorrection.lean#L70) |
| Equal / reserve | `ProjectiveMomentLifting.Equal.reserve` | [EqualReserve.lean:18](ProjectiveMomentLifting/EqualReserve.lean#L18) |
| UniformFrame / weak density | `ProjectiveMomentLifting.UniformFrame.weak_density` | [UniformDensity.lean:63](ProjectiveMomentLifting/UniformDensity.lean#L63) |
| UniformFrame / real gamma | `ProjectiveMomentLifting.UniformFrame.real_gamma` | [UniformGamma.lean:49](ProjectiveMomentLifting/UniformGamma.lean#L49) |
| UniformFrame / complex gamma | `ProjectiveMomentLifting.UniformFrame.complex_gamma` | [UniformGamma.lean:52](ProjectiveMomentLifting/UniformGamma.lean#L52) |
| OrthoRows / sum Q w | `ProjectiveMomentLifting.OrthoRows.sum_Q_w` | [OrthoRows.lean:103](ProjectiveMomentLifting/OrthoRows.lean#L103) |
| OrthoRows / Q rotation | `ProjectiveMomentLifting.OrthoRows.Q_rotation` | [OrthoRows.lean:96](ProjectiveMomentLifting/OrthoRows.lean#L96) |
| OrthoLaw / probabilities | `ProjectiveMomentLifting.OrthoLaw.probabilities` | [OrthoProbability.lean:14](ProjectiveMomentLifting/OrthoProbability.lean#L14) |
| OrthoLaw / lifts | `ProjectiveMomentLifting.OrthoLaw.lifts` | [OrthoBounds.lean:26](ProjectiveMomentLifting/OrthoBounds.lean#L26) |
| OrthoLaw / real three | `ProjectiveMomentLifting.OrthoLaw.real_three` | [OrthoBounds.lean:56](ProjectiveMomentLifting/OrthoBounds.lean#L56) |
| OrthoLaw / real general | `ProjectiveMomentLifting.OrthoLaw.real_general` | [OrthoBounds.lean:61](ProjectiveMomentLifting/OrthoBounds.lean#L61) |
| OrthoLaw / real improved | `ProjectiveMomentLifting.OrthoLaw.real_improved` | [OrthoBounds.lean:66](ProjectiveMomentLifting/OrthoBounds.lean#L66) |
| OrthoLaw / complex three | `ProjectiveMomentLifting.OrthoLaw.complex_three` | [OrthoBounds.lean:71](ProjectiveMomentLifting/OrthoBounds.lean#L71) |
| OrthoLaw / complex general | `ProjectiveMomentLifting.OrthoLaw.complex_general` | [OrthoBounds.lean:76](ProjectiveMomentLifting/OrthoBounds.lean#L76) |
| OrthoLaw / lower | `ProjectiveMomentLifting.OrthoLaw.lower` | [OrthoLower.lean:61](ProjectiveMomentLifting/OrthoLower.lean#L61) |
| OrthoLaw / at one | `ProjectiveMomentLifting.OrthoLaw.at_one` | [OrthoLower.lean:132](ProjectiveMomentLifting/OrthoLower.lean#L132) |
| OrthoLaw / at zero | `ProjectiveMomentLifting.OrthoLaw.at_zero` | [OrthoLower.lean:139](ProjectiveMomentLifting/OrthoLower.lean#L139) |
| Moving / forced | `ProjectiveMomentLifting.Moving.forced` | [MovingPrice.lean:65](ProjectiveMomentLifting/MovingPrice.lean#L65) |
| Moving / complex exact | `ProjectiveMomentLifting.Moving.complex_exact` | [MovingExact.lean:16](ProjectiveMomentLifting/MovingExact.lean#L16) |
| Moving / real exact | `ProjectiveMomentLifting.Moving.real_exact` | [MovingExact.lean:35](ProjectiveMomentLifting/MovingExact.lean#L35) |
| Moving / real strict | `ProjectiveMomentLifting.Moving.real_strict` | [MovingReversal.lean:19](ProjectiveMomentLifting/MovingReversal.lean#L19) |
| Moving / complex strict | `ProjectiveMomentLifting.Moving.complex_strict` | [MovingReversal.lean:33](ProjectiveMomentLifting/MovingReversal.lean#L33) |
| Free / real lower | `ProjectiveMomentLifting.Free.real_lower` | [FreeLower.lean:38](ProjectiveMomentLifting/FreeLower.lean#L38) |
| Free / complex lower | `ProjectiveMomentLifting.Free.complex_lower` | [FreeLower.lean:42](ProjectiveMomentLifting/FreeLower.lean#L42) |
| Free / strict gap | `ProjectiveMomentLifting.Free.strict_gap` | [FreeLower.lean:46](ProjectiveMomentLifting/FreeLower.lean#L46) |
| Cyclic / real three bound | `ProjectiveMomentLifting.Cyclic.real_three_bound` | [OrbitQuotient.lean:14](ProjectiveMomentLifting/OrbitQuotient.lean#L14) |
| Cyclic / real three | `ProjectiveMomentLifting.Cyclic.real_three` | [OrbitQuotient.lean:18](ProjectiveMomentLifting/OrbitQuotient.lean#L18) |
| JointBound.Sector / real double triangle | `ProjectiveMomentLifting.JointBound.Sector.real_double_triangle` | [AngularCeiling.lean:32](ProjectiveMomentLifting/AngularCeiling.lean#L32) |
| Odd / real five | `ProjectiveMomentLifting.Odd.real_five` | [OddQuotient.lean:48](ProjectiveMomentLifting/OddQuotient.lean#L48) |
| Odd / real seven | `ProjectiveMomentLifting.Odd.real_seven` | [OddQuotient.lean:51](ProjectiveMomentLifting/OddQuotient.lean#L51) |
| Odd / real five lt | `ProjectiveMomentLifting.Odd.real_five_lt` | [OddQuotient.lean:54](ProjectiveMomentLifting/OddQuotient.lean#L54) |
| Odd / real seven lt | `ProjectiveMomentLifting.Odd.real_seven_lt` | [OddQuotient.lean:57](ProjectiveMomentLifting/OddQuotient.lean#L57) |
| Elevated / real upper | `ProjectiveMomentLifting.Elevated.real_upper` | [ElevatedQuotient.lean:16](ProjectiveMomentLifting/ElevatedQuotient.lean#L16) |
| Elevated / complex four upper | `ProjectiveMomentLifting.Elevated.complex_four_upper` | [ElevatedQuotient.lean:20](ProjectiveMomentLifting/ElevatedQuotient.lean#L20) |
| Elevated / complex small upper | `ProjectiveMomentLifting.Elevated.complex_small_upper` | [ElevatedQuotient.lean:23](ProjectiveMomentLifting/ElevatedQuotient.lean#L23) |
| Elevated / complex upper | `ProjectiveMomentLifting.Elevated.complex_upper` | [ElevatedQuotient.lean:27](ProjectiveMomentLifting/ElevatedQuotient.lean#L27) |
| Elevated / real quotient | `ProjectiveMomentLifting.Elevated.real_quotient` | [ElevatedQuotient.lean:31](ProjectiveMomentLifting/ElevatedQuotient.lean#L31) |
| Elevated / complex four | `ProjectiveMomentLifting.Elevated.complex_four` | [ElevatedQuotient.lean:35](ProjectiveMomentLifting/ElevatedQuotient.lean#L35) |
| Elevated / complex small | `ProjectiveMomentLifting.Elevated.complex_small` | [ElevatedQuotient.lean:38](ProjectiveMomentLifting/ElevatedQuotient.lean#L38) |
| Elevated / complex large | `ProjectiveMomentLifting.Elevated.complex_large` | [ElevatedQuotient.lean:42](ProjectiveMomentLifting/ElevatedQuotient.lean#L42) |
| Elevated / complex quotient | `ProjectiveMomentLifting.Elevated.complex_quotient` | [ElevatedQuotient.lean:46](ProjectiveMomentLifting/ElevatedQuotient.lean#L46) |
| Triple / real gamma | `ProjectiveMomentLifting.Triple.real_gamma` | [TripleGamma.lean:10](ProjectiveMomentLifting/TripleGamma.lean#L10) |
| Triple / complex gamma | `ProjectiveMomentLifting.Triple.complex_gamma` | [TripleGamma.lean:15](ProjectiveMomentLifting/TripleGamma.lean#L15) |
| Triple / gamma bounds | `ProjectiveMomentLifting.Triple.gamma_bounds` | [TripleGamma.lean:20](ProjectiveMomentLifting/TripleGamma.lean#L20) |

## AI assistance disclosure

The Lean 4 formalizations in this repository were developed through interaction with generative AI. All statements and proofs are machine-checked by the Lean 4 kernel with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The author takes full responsibility for the repository and the accompanying manuscript.

## Citation and license

Licensed under [Apache-2.0](LICENSE). Citation metadata is provided in [CITATION.cff](CITATION.cff).
