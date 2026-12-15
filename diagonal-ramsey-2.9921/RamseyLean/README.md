# Diagonal Ramsey numbers in Lean

**For all sufficiently large integers \(k\), the diagonal Ramsey number satisfies \(R(k,k)<2.9921^k\).** [Subthree.ramsey_29921](Subthree/RamseyBound.lean) proves this without hypotheses. The constant is exact. The theorem `Subthree.ramsey_29921_nat` gives the equivalent natural-number comparison \(R(k,k)\,10000^k<29921^k\).

[Overlaps/Ramsey.lean](Overlaps/Ramsey.lean) defines \(R(k,k)\) as the least \(m\) such that every simple graph on \(m\) vertices contains a clique or an independent set of size \(k\). The theorem gives the existence of a threshold. It does not specify its numerical value.

[Subthree.ramsey_conclusion](Subthree/RamseyBound.lean) also proves the graph formulation in [Subthree/Listed.lean](Subthree/Listed.lean) and the stronger estimate
\[
\limsup_{k\to\infty}R(k,k)^{1/k}\leq \exp(2\cdot 0.547979446)<2.9921.
\]
After building, use `lake env lean Checks/Check.lean` to inspect the exact types, check the direct graph statement, and print the axiom dependencies. The results are included in `Checks/result.txt`. The full verification instructions appear at the end of this guide.

## Proof guide

| Start here | Formal result |
| --- | --- |
| [Overlaps/Ramsey.lean](Overlaps/Ramsey.lean) | `Overlaps.diagonal` proves the earlier 3.135 result. |
| [Subthree/Listed.lean](Subthree/Listed.lean) | `Conclusion` specifies the root limit and eventual strict inequalities for the least forcing number. `of_list` reduces it to admissibility of the full list of plans. |
| [Subthree/Bridge.lean](Subthree/Bridge.lean) | `counterexample` turns failure of that conclusion into a listed plan and a sequence of maximizing graph states. |
| [Subthree/WindowBridge.lean](Subthree/WindowBridge.lean) | `of_windows` uses a limiting law with independent increments and a strict separation of the regular marginals. It proves the upper bound under the common change of intensity. |
| [Subthree/RecordBridge.lean](Subthree/RecordBridge.lean) | `of_records` derives this separation from a spectral representation, fee and scalar inequalities, and 69 lower bounds on independent expectations. |
| [Subthree/FeeBridge.lean](Subthree/FeeBridge.lean) | `of_fees` discharges record coverage given regular cost estimates. |
| [Subthree/PriceBridge.lean](Subthree/PriceBridge.lean) | `of_rank_tests` reduces those estimates to a ball inequality and a family of scalar tests. |
| [Subthree/MomentBridge.lean](Subthree/MomentBridge.lean) | `of_moments` derives the ball inequality from specific optimization and probability inputs. |
| [Subthree/GaussianBridge.lean](Subthree/GaussianBridge.lean) | `of_gaussian_tests` proves the radial and replacement inputs and specifies the distributions in the cost tests. |
| [Subthree/LevelBridge.lean](Subthree/LevelBridge.lean) | `of_level_tests` reduces the optimization input to two moment conditions for an explicit measure on a level set. |
| [Subthree/BallBridge.lean](Subthree/BallBridge.lean) | `gaussian_balls` proves the ball inequality, including stationarity. `of_scalar_tests` uses it directly. |
| [Subthree/ScalarBridge.lean](Subthree/ScalarBridge.lean) | `regular_fees` proves the regular cost inequalities for all listed requests. |
| [Subthree/ExtremeBridge.lean](Subthree/ExtremeBridge.lean) | `of_reduced` gives the 2.9921 implication from sign conditions on finite arrays, estimates on the two parameter segments and the common graph limit. |
| [Subthree/GammaBridge.lean](Subthree/GammaBridge.lean) | `of_gamma_order` reduces all these sign conditions to a single statement about inverse transforms of finite products of gamma factors. |
| [Subthree/GammaOrder.lean](Subthree/GammaOrder.lean) | `gamma_order` and `signs` prove the sign conditions with no assumptions. |
| [Subthree/SegmentBridge.lean](Subthree/SegmentBridge.lean) | `of_segments` needs only the segment estimates and the common graph limit. |
| [Subthree/DiscreteBridge.lean](Subthree/DiscreteBridge.lean) | `of_discrete` reduces the integrals to finite sums over the continuous segments and uses exact row comparisons. |
| [Subthree/CellBridge.lean](Subthree/CellBridge.lean) | `of_cells` permits a finite adaptive subdivision for each pair of mass segments. It carries the error through all interpolation steps. |
| [Subthree/BlockBridge.lean](Subthree/BlockBridge.lean) | `of_blocks` accepts rounded, packed tables and supports shorter frequency sums in individual leaves. |
| [Subthree/CumulantTable.lean](Subthree/CumulantTable.lean) | `certified` checks the accuracy of a whole table of cumulants. [SampleTables](Subthree/SampleTables.lean) proves two instances. [LogTables](Subthree/LogTables.lean) imports 2,332 more. |
| [Subthree/PatchBlock.lean](Subthree/PatchBlock.lean) | `Patch.leaf` combines a pair of rectangles, control of the modulus and error, and an integer comparison to produce a single leaf of the cover. |
| [Subthree/RowCertificate.lean](Subthree/RowCertificate.lean) | `Rows.R038.valid` proves the independent-law estimate for the 32nd paired row at threshold 0.64955458. |
| [Subthree/FullRows.lean](Subthree/FullRows.lean) | Lean proves the full set of 69 expectation bounds. The resulting implication needs the common graph limit, its representation and its prices. |
| [Subthree/CommonSubsequence.lean](Subthree/CommonSubsequence.lean) | The graph split, two approximations, sign, uniform orthogonality, right projections and rectangle estimates hold on one subsequence. |
| [Subthree/RunDeletions.lean](Subthree/RunDeletions.lean) | Every graph run satisfies the deleted prices in Section 40. |
| [Subthree/RunLimitConclusion.lean](Subthree/RunLimitConclusion.lean) | The 2.9921 implication uses the common limit hypothesis for each listed run. |
| [Subthree/RunMixedHierarchy.lean](Subthree/RunMixedHierarchy.lean) | Mixed projection and standardized moments on common refinements. |
| [Subthree/RunMixedCone.lean](Subthree/RunMixedCone.lean) | Uniform trace cap for the quadratic coefficient after radial projection. |
| [Subthree/RunLikelihoodCut.lean](Subthree/RunLikelihoodCut.lean) | The graph projection estimate for fixed truncations. |
| [Subthree/RunBoundedTransfer.lean](Subthree/RunBoundedTransfer.lean) | Weighted comparison for bounded continuous transforms. |
| [Subthree/RunGaussianCriterion.lean](Subthree/RunGaussianCriterion.lean) | Gaussian reference estimates suffice for the regular tilts. |
| [Subthree/RunTypicalPrice.lean](Subthree/RunTypicalPrice.lean) | Price bound on the clamped reference spectra. |
| [Subthree/LikelihoodGaussianVerified.lean](Subthree/LikelihoodGaussianVerified.lean) | Uniform approximation of the Gaussian likelihood. |
| [Subthree/RunRegularTilts.lean](Subthree/RunRegularTilts.lean) | Regular tilts for both colours in every graph run. |
| [Subthree/RunThreePrices.lean](Subthree/RunThreePrices.lean) | Unmasked graph prices on rectangles. |
| [Subthree/LoebLaw.lean](Subthree/LoebLaw.lean) | Probability measure realizing the graph events. |
| [Subthree/LoebIntegral.lean](Subthree/LoebIntegral.lean) | Integration of scalar sample limits. |
| [Subthree/LoebJoint.lean](Subthree/LoebJoint.lean) | Joint law and conditional moment recursions for countably many rectangular Gram entries. |
| [Subthree/RunJointConclusion.lean](Subthree/RunJointConclusion.lean) | Conditional implication from common graph samples with marks. |
| [Subthree/RunConditionalGaussian.lean](Subthree/RunConditionalGaussian.lean) | Joint conditional normality of the two Gaussian remainders. |
| [Subthree/LoebGaussianDet.lean](Subthree/LoebGaussianDet.lean) | Correlation for two sums of squares of jointly centred normal variables. |
| [Subthree/RunQuadraticAssociation.lean](Subthree/RunQuadraticAssociation.lean) | Association given the quadratic representation. |
| [Subthree/LoebSpectrumLimit.lean](Subthree/LoebSpectrumLimit.lean) | Closure of the spectral laws under the specified limits. |
| [Subthree/RunRegularRealization.lean](Subthree/RunRegularRealization.lean) | Both regular spectral laws and association with room for additional observations. |
| [Subthree/RunProcessConclusion.lean](Subthree/RunProcessConclusion.lean) | Conditional implication from the marked process on each split. |
| [Subthree/RunDeletionConclusion.lean](Subthree/RunDeletionConclusion.lean) | Conditional bound from the ordered tests on the graph sample. |

## How the final implication is discharged

[RunDeletionConclusion](Subthree/RunDeletionConclusion.lean) gives a conditional implication. [RunOrderedTests](Subthree/RunOrderedTests.lean) verifies its mathematical input using the graph and probability constructions below. [RunDeletionProof](Subthree/RunDeletionProof.lean) applies this verification to each three-piece graph decomposition. [RamseyBound](Subthree/RamseyBound.lean) combines the proofs into the unconditional result.

## Weighted overlaps and prediction

[RetainedLimit](Subthree/RetainedLimit.lean) proves that the mass of retained rows tends to one and gives one error tending to zero for both colours. [InputRun](Subthree/InputRun.lean) supplies the two matrix inputs for an actual run. It also identifies their overlaps with the columns in the finite graph reduction. [GramControl](Subthree/GramControl.lean) and [OverlapMoments](Subthree/OverlapMoments.lean) bound the overlaps in both orientations. [GraphEstimates](Subthree/GraphEstimates.lean) gives vanishing averages uniformly over rectangles.

[Projections](Subthree/Projections.lean) verifies regularity of arrays with subgaussian projections. The list estimates in [ListEstimates](Subthree/ListEstimates.lean) include fractional labels. [FractionalTail](Subthree/FractionalTail.lean) applies the tangent inequality for an exponential to a choice of labels of largest linear score.

[DegreeLemma](Subthree/DegreeLemma.lean) gives explicit bounds on the joint frequencies. [ExceptionalSum](Subthree/ExceptionalSum.lean) proves a packing argument. If every batch of at most \(n\) entries has total at most \(n\delta/2\), then no such batch can contain more than \(n/2\) entries of size at least \(\delta\). A maximal batch must already contain every exceptional row. This bounds the total weight directly.

[ObservationLemma](Subthree/ObservationLemma.lean) constructs one finite refinement for all tuple lengths. [ObservationResponse](Subthree/ObservationResponse.lean) replaces an auxiliary randomized observation by the choice of a maximizing value for each row. [TuplePrediction](Subthree/TuplePrediction.lean) then bounds the total error for tuples by induction. [InformationRates](Subthree/InformationRates.lean) proves the asymptotic estimates for a common penalty.

[MixedPrediction](Subthree/MixedPrediction.lean) bounds the mean squared errors of prediction and of refinement, allowing different observations in the two coordinates. [SparseApprox](Subthree/SparseApprox.lean) approximates the second moment matrix of residual labels to any prescribed accuracy. [SchurLabels](Subthree/SchurLabels.lean) proves a uniform operator bound for the approximating matrices. These results address the finite estimates and rates for prediction in Section 8.

## Limiting operators and predictions

[LimitSpace](Subthree/LimitSpace.lean) constructs the Hilbert space of bounded sequences modulo zero distance for a fixed nonprincipal ultrafilter. [DiagonalSpace](Subthree/DiagonalSpace.lean) proves completeness. [LimitConstraints](Subthree/LimitConstraints.lean) handles representatives subject to countably many conditions. [LimitMaps](Subthree/LimitMaps.lean) descends operators and adjoint identities to the quotient.

Use matrices divided by \(n\) for the row space and by \(\sqrt n\) for the rectangular generators. An operator bound \(C\) for a row operator becomes \(C/n\) in these coordinates. [StableSpace](Subthree/StableSpace.lean) projects onto the closure of this class. [Nuclear](Subthree/Nuclear.lean) identifies the dual trace norm with the sum of singular values. [NuclearProjection](Subthree/NuclearProjection.lean) identifies the kernel with the classes admitting representatives of vanishing normalized trace norm. The key step in [TraceKernel](Subthree/TraceKernel.lean) takes a nearest point in one operator norm ball. Its inner product with the original representative tends to zero by orthogonality. This controls both its own squared norm and every trace pairing against the residual.

[CommonObservation](Subthree/CommonObservation.lean) gives a common partition for a finite family of lists, allowing a prescribed initial partition. [ConditionalCounts](Subthree/ConditionalCounts.lean) proves the projection identity of Section 8 for the original weighted counts. It identifies the prediction with conditional expectation on two cells. Different suitable partitions give the same prediction up to errors smaller than any inverse logarithmic power. [PredictionNuclear](Subthree/PredictionNuclear.lean) bounds the nuclear norm of the prediction by a subpolynomial function.

[WeakTrace](Subthree/WeakTrace.lean) and [GeneratorWeak](Subthree/GeneratorWeak.lean) justify weak approximation after projection. [GeneratedSpaces](Subthree/GeneratedSpaces.lean) proves orthogonality of the two generated spaces under the mixed trace condition. [MatrixActions](Subthree/MatrixActions.lean) proves that operator bounded multipliers commute with the projection between the corresponding spaces. [BoundedAndSeparate](Subthree/BoundedAndSeparate.lean) transfers approximations of a coefficient Gram matrix by bounded operators and finite sums of separate products to a description of the removed part of the row product. [PolarPairing](Subthree/PolarPairing.lean) supplies the inequality used to test it against the orthogonal complement.

## A common decomposition into positive operators

[CommonFactor](Subthree/CommonFactor.lean) lists the hypotheses on a family of generators. One generator must recover each member of any given finite collection by a bounded right multiplier. Its coefficient support must have controlled size. Its Gram matrix must be approximable in normalized trace norm by a bounded coefficient algebra, and the projected products with an inserted algebra element must belong to the specified space.

[SpectralEstimate](Subthree/SpectralEstimate.lean) compares the capped inverses of two symmetric matrices in their two eigenbases. [CappedApprox](Subthree/CappedApprox.lean) uses polynomial approximation for one error in operator norm and the spectral estimate for the other in Frobenius norm. [WeakInsertion](Subthree/WeakInsertion.lean) passes these estimates through a pair of rectangular factors. [SupportAction](Subthree/SupportAction.lean) constructs a support projection in the limiting space.

[OrthogonalReplacement](Subthree/OrthogonalReplacement.lean) makes two projections exactly orthogonal on every finite space. The proof compresses one to the complement of the other and rounds its eigenvalues. The change in Frobenius norm is at most four times the norm of their product. [SimultaneousAction](Subthree/SimultaneousAction.lean) makes one diagonal choice for the entire family. [RootCommutator](Subthree/RootCommutator.lean) shows that the error in replacing \(DE\) by \(D^{1/2}ED^{1/2}\) is bounded by the norm of \(DE-ED\).

[CommonDecomposition](Subthree/CommonDecomposition.lean) gives three positive pieces of each operator, assuming the two families are admissible, generate orthogonal product spaces and are preserved by the operators. [PositiveSum](Subthree/PositiveSum.lean) proves the sum identity on the finite spaces and the normalized error estimate in the ultralimit. [PieceRectangles](Subthree/PieceRectangles.lean) gives uniform orthogonality on rectangles assuming the generators allow row restrictions. [ComplementTests](Subthree/ComplementTests.lean) supplies the complementary tests of Section 12, including extension to vectors satisfying a transport condition.

## List operators and the transfer estimate

The cubic padding in [AdmissibleLists](Subthree/AdmissibleLists.lean) places all fixed-width list generators on common coefficient spaces. [SplitMixer](Subthree/SplitMixer.lean) and [ListInsertions](Subthree/ListInsertions.lean) split a signed sparse matrix into two nonnegative parts and apply them to fractional labels after a common rescaling. [IndicatorEquivalence](Subthree/IndicatorEquivalence.lean) proves that binary labels generate the same closed space. [CountApprox](Subthree/CountApprox.lean) uses one partition to approximate a finite family by counts minus their conditional predictions.

[JointEntropy](Subthree/JointEntropy.lean) proves the auxiliary entropy inequality for arbitrary finite probability spaces. [CoinVariance](Subthree/CoinVariance.lean) expands one factor of a squared score, bounding the change in its expectation on forcing one success. [SparseBound](Subthree/SparseBound.lean) estimates the positive responses, and [PositiveAdjoint](Subthree/PositiveAdjoint.lean) controls negative responses directly by using the positive adjoint itself as a test. [TransferTest](Subthree/TransferTest.lean) supplies the mixed estimate in either graph orientation. [SharpLimit](Subthree/SharpLimit.lean) checks the two limits.

## From graph overlaps to count kernels

[SignLimit](Subthree/SignLimit.lean) obtains a sine test by replacing each coordinate by equal smaller copies and taking a complex Euler limit. [ClassCharges](Subthree/ClassCharges.lean) accounts for column classes by squared length. [ProjectionEstimate](Subthree/ProjectionEstimate.lean) and [ProjectionInput](Subthree/ProjectionInput.lean) give the exponential projection bound for each orientation.

[FiniteTransfer](Subthree/FiniteTransfer.lean) truncates the fractional responses in the auxiliary test. [ListTransport](Subthree/ListTransport.lean) transfers the result to the limiting list spaces, and [RunLists](Subthree/RunLists.lean) applies it to the graph sequence. [RunKernel](Subthree/RunKernel.lean) gives a pointwise sum of positive kernels. [CountAverages](Subthree/CountAverages.lean) controls averages against arbitrary lists and against rectangles using one common partition. The three-part refinement in [RunCountPiece](Subthree/RunCountPiece.lean) uses the quadratic space and its orthogonality, verified below.

## Tensor pairings

[PrimitiveBlocks](Subthree/PrimitiveBlocks.lean) proves orthogonality when a split cuts through a primitive block. [PrimitiveBessel](Subthree/PrimitiveBessel.lean) counts the distinct placements of repeated primitive tensors and applies Bessel's inequality. [SlotInequality](Subthree/SlotInequality.lean) obtains the factorial estimate. [SlotSuppression](Subthree/SlotSuppression.lean) allows different real growth exponents on each slot. The even moment of order 2s has growth at most (M sᵇ)ˢ in the notation used here, so the corresponding norm exponent is b/2.

[EvaluationMoments](Subthree/EvaluationMoments.lean) controls even moments directly on tensor powers. [ZeroEvaluation](Subthree/ZeroEvaluation.lean) identifies vanishing in mean square by tests against bounded weights. [PairingTheorem](Subthree/PairingTheorem.lean) proves the closed-span conclusion for arbitrary finite sets of slots under the hypotheses of Section 10. [FirstFailure](Subthree/FirstFailure.lean) proves the nonzero primitive remainder statement for Section 17. The argument projects off the pairing space and tests the remainder on one split at a time.

## Quadratic generators and the mixed trace estimate

[QuadraticGrowth](Subthree/QuadraticGrowth.lean) derives the pairing hypotheses from directional subgaussian moments. [AdmissibleQuadratic](Subthree/AdmissibleQuadratic.lean) verifies packing, support and the coefficient algebra condition for the quadratic family. It uses [FourTerms](Subthree/FourTerms.lean) for the three pairing layouts and [ClosedTraceEstimate](Subthree/ClosedTraceEstimate.lean) for compression to the support.

[EighthMoment](Subthree/EighthMoment.lean) proves the normalized fourth-power sum over Bessel families tends to zero. [FrameBound](Subthree/FrameBound.lean) splits off one untouched block for every placement of the chosen primitive pair. [CrossTrace](Subthree/CrossTrace.lean) applies trace duality and a scalar cutoff for fractional lists to prove orthogonality of the generated spaces.

[RunQuadratic](Subthree/RunQuadratic.lean) proves this orthogonality for the graph row spaces. Given transport of the quadratic spaces by the two rectangular graph operators and their transposes, it obtains the common three-way split. [RunRectangles](Subthree/RunRectangles.lean) and [RemainderTests](Subthree/RemainderTests.lean) give the exact kernel sum, rectangle bounds and vanishing list and subgaussian square tests for that split. Both the transport hypothesis and the extension to all regular tests are proved below.

## Quadratic approximation and the sign inequality

[RemovedBounded](Subthree/RemovedBounded.lean) and [RunKernelSpan](Subthree/RunKernelSpan.lean) obtain the mean-square approximation of the first kernel, conditional on the common three projections. Terms come from subgaussian quadratic generators and bounded products of separate row tests.

[IntegralTilt](Subthree/IntegralTilt.lean) proves the product entropy estimate with an auxiliary probability space. [GaussianCost](Subthree/GaussianCost.lean), [OrthogonalLaw](Subthree/OrthogonalLaw.lean) and [QuadraticTilt](Subthree/QuadraticTilt.lean) compute the Gaussian change of variables and test the response against an arbitrary admissible covariance. [PowerSeries](Subthree/PowerSeries.lean) controls the Taylor remainder using a fourth moment. [ResponseTest](Subthree/ResponseTest.lean) gives the resulting uniform inequality.

[QuadraticResponse](Subthree/QuadraticResponse.lean) uses the positive spectral cutoff and the vector restriction estimate to obtain mean-square approximation by positive matrices under a fixed trace bound. [RunResponse](Subthree/RunResponse.lean) supplies this conclusion in both orientations for each graph matrix. [SquareSign](Subthree/SquareSign.lean) proves the asymptotic sign inequality uniformly for regular arrays and bounded nonnegative multipliers, independently of the three projections. The next step is transport of the quadratic spaces.

## The graph decomposition

[SubgaussianPartition](Subthree/SubgaussianPartition.lean) maximizes predictable energy less the entropy cost. A binary refinement gives a two-sided tail estimate for the residual in every direction. [EntropyResponse](Subthree/EntropyResponse.lean) combines a trace estimate on the cells with the rectangular operator bound. [TraceApproximation](Subthree/TraceApproximation.lean) removes one large positive eigenvalue at each step until the squared error is small. [RayReplacement](Subthree/RayReplacement.lean) bounds the error from centering each resulting vector on its observation.

[FiniteQuadTransfer](Subthree/FiniteQuadTransfer.lean) first fixes an accuracy and obtains a fixed number of terms and common moment constants. [TransferClosure](Subthree/TransferClosure.lean) transfers the estimates to the closed span. [GraphProjections](Subthree/GraphProjections.lean) gives one three-part split of both graph overlaps. The list part uses the first projector, the quadratic part uses the second, and the remainder uses the third.

[NoSquares](Subthree/NoSquares.lean) and [GraphOrthogonality](Subthree/GraphOrthogonality.lean) establish the extension to all regular arrays and the two uniform vanishing tests. [PredictionApproximation](Subthree/PredictionApproximation.lean) realizes the count approximation in the underlying vertex law. [CommonSubsequence](Subthree/CommonSubsequence.lean) proves that a single ordinary subsequence preserves the tests, projection bounds, rectangle estimates and both approximations to arbitrary fixed accuracy.

## Remainder estimates and the intermediate spectrum

[GramFactor](Subthree/GramFactor.lean) constructs a contraction between two realizations when the Gram matrices are ordered. [GramExponential](Subthree/GramExponential.lean) transfers the overlap tail estimate by comparing entrywise powers and averaging the hyperbolic cosine series. [GraphPrior](Subthree/GraphPrior.lean) proves the length, covariance, overlap and projection estimates for every projected graph piece. [QuadraticPrior](Subthree/QuadraticPrior.lean) treats positive quadratic tests.

[BandMass](Subthree/BandMass.lean) identifies a selected part of the squared spectral mass with the mixed moment of the original overlap and the projected quadratic features. [BandCut](Subthree/BandCut.lean) constructs the common compression and [ScaledEnergy](Subthree/ScaledEnergy.lean) controls the rescaled sum of squares. [ResponsePrior](Subthree/ResponsePrior.lean), [BandMeans](Subthree/BandMeans.lean), [BandEnergy](Subthree/BandEnergy.lean), [SecondQuadratic](Subthree/SecondQuadratic.lean) and [BandFourth](Subthree/BandFourth.lean) give explicit finite bounds for the column responses and the quadratic terms in the test.

[LinearKernel](Subthree/LinearKernel.lean) computes the linear term. [CubicTrace](Subthree/CubicTrace.lean) proves
\[
  \langle M,X\rangle^3\le \|M\|_F^2\operatorname{tr}(X)\langle M,X^2\rangle
\]
for positive semidefinite matrices, by applying Cauchy–Schwarz at two half powers. [LinearSignal](Subthree/LinearSignal.lean) uses this inequality to bound the cube of the selected mass by the payoff of the uncompressed test after normalization. This removes the auxiliary low eigenvalue split at the end of Section 16.

## Trace estimates and the Gaussian test

[LinearRate](Subthree/LinearRate.lean) proves an explicit inverse square root bound in the compression threshold. [BandEnergyTrace](Subthree/BandEnergyTrace.lean) and [SecondTrace](Subthree/SecondTrace.lean) control the two quadratic trace norms. [TruncatedTrace](Subthree/TruncatedTrace.lean) constructs a bounded replacement for the linear kernel. Cutting at three successive powers of the same parameter yields a reciprocal error by a twelfth moment estimate and two applications of the exponential column and row tests.

[GaussianShear](Subthree/GaussianShear.lean) realizes the block covariance by a triangular shear. [FactorValues](Subthree/FactorValues.lean) splits a signed correction with both mean costs bounded by its trace norm. [CorrectedGaussian](Subthree/CorrectedGaussian.lean) and [ShearTest](Subthree/ShearTest.lean) give the entropy inequality including the independent shift pair and the two marginal factors. The integral identities allow zero probability rows and columns.

[RemovedMass](Subthree/RemovedMass.lean) and [TrimmedTaylor](Subthree/TrimmedTaylor.lean) bound the effect of capping the marginals. [NormalizedBand](Subthree/NormalizedBand.lean), [BandTaylor](Subthree/BandTaylor.lean), [BandWeights](Subthree/BandWeights.lean) and [GraphTestRate](Subthree/GraphTestRate.lean) give the entropy inequality, linearization error, fourth moment and a uniform positive rate on the graph itself.

## Spectral tightness and flat subspaces

[BudgetEstimates](Subthree/BudgetEstimates.lean) and [TestPayoff](Subthree/TestPayoff.lean) give a bound for the amplitude times the signal that is independent of the amplitude. [MassPrice](Subthree/MassPrice.lean) transfers this to the cube of the selected mass. [ParameterChoice](Subthree/ParameterChoice.lean) chooses the step and both endpoints before the graph is given. [SpectralWindow](Subthree/SpectralWindow.lean) proves uniform small mass between the two cutoffs for the full rows.

[SliceCover](Subthree/SliceCover.lean) and [SliceTransfer](Subthree/SliceTransfer.lean) bound the discarded spectrum by a constant plus a quadratic term. Pairing with the selected part of a smaller Gram matrix gives the estimate for all dominated kernels. [SpectralTightness](Subthree/SpectralTightness.lean) proves a uniform version of the theorem in Sections 15 and 16. [RunTightness](Subthree/RunTightness.lean) applies it to the graph for all decreasing orderings, including ties.

[FlagFamily](Subthree/FlagFamily.lean) packages large coordinates as admissible label lists. [FlagDetection](Subthree/FlagDetection.lean) lower bounds their self matches by their first moments. [RemainderFlat](Subthree/RemainderFlat.lean) gives one sequence of subspaces for all thresholds, losing a vanishing fraction of the squared power in dimension. [FlatUniform](Subthree/FlatUniform.lean) proves the uniform fourth moment estimate after projection and truncation.

[RunFixedAlternative](Subthree/RunFixedAlternative.lean) shows that any failure of the required compactness forces a fixed positive interval at the scale of the reciprocal power. [RemainderThird](Subthree/RemainderThird.lean) derives the third moment and all initial bounds for localization. [RankLimit](Subthree/RankLimit.lean) proves the projection estimate of Section 17 assuming compactness.

## From a large fourth moment to two projections

[TrimThird](Subthree/TrimThird.lean) preserves a positive third moment after prescribed subspace losses and simultaneous cuts in the three tensor splits. [AmplifiedSignal](Subthree/AmplifiedSignal.lean) gives the lower bound for the iterated contraction in Section 22. [RectangularSums](Subthree/RectangularSums.lean) supplies the matrix bounds for both orientations.

[MatrixStrength](Subthree/MatrixStrength.lean) uses a cubic trace inequality to pass from a large mean Schatten fourth power to an adjoint estimate. [SixthBound](Subthree/SixthBound.lean) controls the sixth power and [CappedRecovery](Subthree/CappedRecovery.lean) preserves the adjoint estimate after an upper spectral cut. [IndependentCosts](Subthree/IndependentCosts.lean) controls both independent quadratic tests. [OneRowBounds](Subthree/OneRowBounds.lean) selects a single row by averaging a linear combination of the gain and costs.

[CutPairing](Subthree/CutPairing.lean) controls both lower spectral cuts by the original trace. [TwoProjections](Subthree/TwoProjections.lean) obtains two projections in the prescribed spaces with traces at most a constant times the power and uniformly bounded fourth moments. [PairThird](Subthree/PairThird.lean) identifies their pairing with the squared norm of the projected tensor and restores the remaining slot. [LocalWitness](Subthree/LocalWitness.lean) combines these steps given the large-section estimate `Sections`.

## Paired projections and regression

[PackWitnesses](Subthree/PackWitnesses.lean) iterates the witness theorem with a trace budget and [PairedFamilies](Subthree/PairedFamilies.lean) constructs a linear number of orthogonal pairs under the large-section hypothesis. [BlockSquares](Subthree/BlockSquares.lean) controls the sum of squared overlap kernels by projecting a tensor square. [WeightedDrop](Subthree/WeightedDrop.lean) and [ClippedGain](Subthree/ClippedGain.lean) give a direct truncation estimate with a fixed cutoff preserving positive signal.

[WhiteSignal](Subthree/WhiteSignal.lean) normalizes the retained covariance directions. [FitRows](Subthree/FitRows.lean) constructs a bounded regression with large trace. The product observations use rectangular matrices. [RegressionBlocks](Subthree/RegressionBlocks.lean) proves the exact Gram sum. [RegressionBessel](Subthree/RegressionBessel.lean) and [UpperRange](Subthree/UpperRange.lean) bound the upper spectral mass. [GraphTailCases](Subthree/GraphTailCases.lean) proves that a failure of compactness forces small sections or a fitted family satisfying the upper estimate.

[DimensionFreeTests](Subthree/DimensionFreeTests.lean) extends the quadratic test for the graph remainder from linear dimension to all finite dimensions by spectral compression. [PairTransfer](Subthree/PairTransfer.lean) uses a second spectral projection and truncation to test against bounded arrays with small second Gram moment. [GraphPolar](Subthree/GraphPolar.lean) proves the polar estimate of Section 23 using just fourth and eighth Gram moments of the regular factor.

## Excluding small and middle singular values

[JointPrediction](Subthree/JointPrediction.lean) and [ForecastTrace](Subthree/ForecastTrace.lean) supply the finite predictions and entropy cost in Section 23. [LowerUniform](Subthree/LowerUniform.lean) controls the lower range uniformly. [GraphMiddle](Subthree/GraphMiddle.lean) turns a regression obstruction into a family with a positive amount of middle mass.

[BatchFourth](Subthree/BatchFourth.lean) proves the fourth-moment bound in Section 24 for either relative size of the block dimension and the graph parameter. It uses an estimate on every small subset of blocks. [CompressionCost](Subthree/CompressionCost.lean) bounds the lost trace of a maximal collection of disjoint paired projections. [HighWeights](Subthree/HighWeights.lean) uses a threshold on the contribution of each eigenvector. [StableEffects](Subthree/StableEffects.lean) applies the resulting linear test to each side of a rectangular contraction.

[CycleMass](Subthree/CycleMass.lean) and [CubicAdjoint](Subthree/CubicAdjoint.lean) directly bound the coefficient tensor of the fourth power by testing its cubic part against a rank-one product. [SelectedMass](Subthree/SelectedMass.lean) retains one coordinate of the fourth moment for the joint budget in [SliceBudget](Subthree/SliceBudget.lean). [IntervalMass](Subthree/IntervalMass.lean) and [GeometricMass](Subthree/GeometricMass.lean) sum the resulting costs over the regressors and then over the dyadic intervals.

[NoMiddle](Subthree/NoMiddle.lean) excludes the middle obstruction. [GraphSmallSections](Subthree/GraphSmallSections.lean) proves that failure of compactness on either graph remainder implies small sections.

## Coupling and interpolation on independent lists

[CompareEntropy](Subthree/CompareEntropy.lean) reduces a relative entropy comparison to rational inequalities along a segment of finite measures. [RootInformation](Subthree/RootInformation.lean) bounds the mutual information of a symmetric coupling by its spectral entropy. [FeatureEntropy](Subthree/FeatureEntropy.lean) and [GaussianInformation](Subthree/GaussianInformation.lean) apply this to the Gaussian kernel with a geometric distribution on the feature indices. [CommutatorDual](Subthree/CommutatorDual.lean) bounds the displacement from a factorization of a commutator. [GaussianCoupling](Subthree/GaussianCoupling.lean) supplies both bounds for polynomial differences.

[SumInformation](Subthree/SumInformation.lean) applies the entropy inequality to a test on the whole list. [ListEstimate](Subthree/ListEstimate.lean) chooses the bandwidth and bounds the resulting correlation. [MixedStep](Subthree/MixedStep.lean), [RowProcess](Subthree/RowProcess.lean) and [ProcessScale](Subthree/ProcessScale.lean) propagate centeredness, the exact pairing and the energy estimates as rows are added.

[UniformInterpolation](Subthree/UniformInterpolation.lean) chooses a scale uniformly over row laws and dimensions, conditional on the corrected list and coefficient estimates in [ProcessWitness](Subthree/ProcessWitness.lean).

## Interpolation reduced to one row

[PackingCoefficient](Subthree/PackingCoefficient.lean) expresses the square-free expansion by exact partitions of a finite set. [ActionConvolution](Subthree/ActionConvolution.lean) proves the product rule and [TableUpdate](Subthree/TableUpdate.lean) gives the effect of correcting one block. [ColorCover](Subthree/ColorCover.lean) uses a distinguished slot to show that a partition into proper blocks of one color cannot cover all the slots. [SymmetricDifference](Subthree/SymmetricDifference.lean) derives the polynomial difference identity by exchanging colors.

[CoefficientProcess](Subthree/CoefficientProcess.lean) proves that centering each one-row coefficient suffices on every list. [IndependentContraction](Subthree/IndependentContraction.lean) puts one covariance on each side of a matrix inner product. [InteractionReduction](Subthree/InteractionReduction.lean) removes additional independent blocks using directional variance. [SplitBound](Subthree/SplitBound.lean) and [ListRemainder](Subthree/ListRemainder.lean) prove the list second moment estimate by induction on the number of slots.

[PackedProductMap](Subthree/PackedProductMap.lean) bounds the norm of each product of block maps. [TensorDifference](Subthree/TensorDifference.lean) and [ListDifferences](Subthree/ListDifferences.lean) give the exact difference relation for the coupling. [MonochromeCost](Subthree/MonochromeCost.lean) uses the small complementary contraction or the discount from a larger block. [RowInterpolation](Subthree/RowInterpolation.lean) proves uniform small correlation from the one-row conditions in [ExchangeBudget](Subthree/ExchangeBudget.lean).

## Correcting products and interpolating ordinary tensors

[UpperProjection](Subthree/UpperProjection.lean) and [LowerProjection](Subthree/LowerProjection.lean) supply the two spectral truncations. [DiscardedFourth](Subthree/DiscardedFourth.lean) controls the discarded directions using moments of orders two, four and eight. [BlockCorrectionCost](Subthree/BlockCorrectionCost.lean) bounds the error on every containing block using the two relevant operator norms.

[ResolveEntry](Subthree/ResolveEntry.lean) distinguishes singletons, larger proper blocks and the full block. [FitBlocks](Subthree/FitBlocks.lean) constructs the corrected table by induction in order of block size. [FittedEncoding](Subthree/FittedEncoding.lean) combines all the individual encodings. [FittedModel](Subthree/FittedModel.lean) and [SeedInterpolation](Subthree/SeedInterpolation.lean) discharge the one-row hypotheses of the coupling proof.

[SlotInterpolation](Subthree/SlotInterpolation.lean) proves the qualitative version of the interpolation lemma used in the Ramsey argument. Given a positive error tolerance, it chooses one scale uniformly over laws and dimensions. It uses bounds on every fixed Gram moment and does not assert the explicit rate in the appendix. [PriorInterpolation](Subthree/PriorInterpolation.lean) supplies the moment bounds for the graph prior and its spectral band. [PadEvaluation](Subthree/PadEvaluation.lean), [QuarticProduct](Subthree/QuarticProduct.lean) and [TwoLegBound](Subthree/TwoLegBound.lean) begin the four-input application in Section 22.

## Large sections and compactness for the graph remainders

[TreeOperator](Subthree/TreeOperator.lean) proves the operator bound for every split of the two branches and their central tensor. [TreeColors](Subthree/TreeColors.lean) uses a different color on each of the two input slots of either branch. [LeafFourth](Subthree/LeafFourth.lean) identifies the fourth powers of the relevant matrix sections after fixing one input. [AmplifyingTensor](Subthree/AmplifyingTensor.lean) recovers the positive signal from three successive evaluations of the mixed third moment.

[ForcedSection](Subthree/ForcedSection.lean) uses qualitative interpolation to force a large section in one of the two allowed orientations. [UniformSections](Subthree/UniformSections.lean) works with every permitted projected pair in a fixed spectral interval. [NoSmallSections](Subthree/NoSmallSections.lean) excludes the obstruction in Section 22. [GraphBandCompact](Subthree/GraphBandCompact.lean) proves `Subthree.Run.ThreePieces.band_compact` for both graph remainders using the previous fixed-interval and regression arguments.

## Third moments, ranks of unequal splits and the reduction of equal splits

[CubicIdentity](Subthree/CubicIdentity.lean), [CubicLimit](Subthree/CubicLimit.lean) and [ThirdVanish](Subthree/ThirdVanish.lean) show that every bounded signed third moment vanishes in the full tensor space. [GraphThirdVanish](Subthree/GraphThirdVanish.lean) applies this to both graph remainders.

[AllCrossing](Subthree/AllCrossing.lean) gives an inverse power of the graph parameter for each left slot when a pairing has no pair within the left side. [IntactPair](Subthree/IntactPair.lean) treats the other case by orthogonality. [ThinPairing](Subthree/ThinPairing.lean) extends this to the closed span. [GramTransfer](Subthree/GramTransfer.lean) uses polar decomposition to reduce the unequal-split estimate to a single lower-order Gram test. This avoids constructing a basis of the two-slot space.

[UnequalRanks](Subthree/UnequalRanks.lean), [TwoSideLimit](Subthree/TwoSideLimit.lean), [OrientRanks](Subthree/OrientRanks.lean) and [SingletonRanks](Subthree/SingletonRanks.lean) cover the estimates of Section 18 at the first possible failure. Tests are arbitrary contractions with a Frobenius norm budget. In particular the estimates apply to orthogonal projections of the indicated ranks.

[PolarSeparation](Subthree/PolarSeparation.lean) and [RecoverComponent](Subthree/RecoverComponent.lean) recover a component by a right projection using orthogonality against all left contractions. [TestedRecovery](Subthree/TestedRecovery.lean) verifies this hypothesis for matching spectral cuts. [GroupReduction](Subthree/GroupReduction.lean) reduces any outstanding internal rank obstruction to an equal split with at least three slots on each side, producing the same nonzero limiting tensor from two different right tests.

## Pairing with a moment tensor

[MomentPairing](Subthree/MomentPairing.lean) proves the asymptotic pairing lemma in Section 19, using the qualitative interpolation theorem with bounds on every fixed Gram moment. The hypotheses separate the singleton tests on the moment tensor from the internal rank tests on the form. A slot with an exponential Gram moment serves as the source. The coordinate space may vary with the graph.

[WireOperator](Subthree/WireOperator.lean), [CutInverse](Subthree/CutInverse.lean), [CrossedDeletion](Subthree/CrossedDeletion.lean) and [OneDeletion](Subthree/OneDeletion.lean) bound the effect of deleting the largest singular values. The crossing estimate factors the update through the restricted inverse and the two smaller cuts. [SortedTruncation](Subthree/SortedTruncation.lean) and [TrimmedForm](Subthree/TrimmedForm.lean) finish the simultaneous truncation. [LightUniform](Subthree/LightUniform.lean), [PrepareTruncation](Subthree/PrepareTruncation.lean) and [TruncationLimit](Subthree/TruncationLimit.lean) first choose a common cutoff for the singletons and then the required accuracy for the internal cuts.

[FaceGram](Subthree/FaceGram.lean) bounds each partial evaluation by the product of two Gram norms. [InterpolateForms](Subthree/InterpolateForms.lean) applies the interpolation theorem to a form with a distinguished output. [HighPairing](Subthree/HighPairing.lean) handles five or more slots with at least two inputs of each color.

For order four, [PairGramIdentity](Subthree/PairGramIdentity.lean) identifies a reshaping of the Gram matrix of the contraction of two arrays. Applying the same identity to a rotated array allows either side of a split to supply the estimate in [PairGramBound](Subthree/PairGramBound.lean). [IntactGram](Subthree/IntactGram.lean) covers an intact triple. [DoubledOperator](Subthree/DoubledOperator.lean), [DoubledGram](Subthree/DoubledGram.lean) and [DoubledForm](Subthree/DoubledForm.lean) verify the required bounds for the six-slot tensor. [TripleEstimate](Subthree/TripleEstimate.lean) bounds the squared energy and [FourPairing](Subthree/FourPairing.lean) uses Cauchy–Schwarz to finish.

## All orders of the graph remainders

[GraphAllOrders](Subthree/GraphAllOrders.lean) proves primitive vanishing and capture by pairings at all positive orders for both graph remainders. [AllOrders](Subthree/AllOrders.lean) proves the general induction with prior and spectral compactness hypotheses. This completes the elimination of unpaired moments in Sections 17 through 20.

[MaskedMomentRows](Subthree/MaskedMomentRows.lean) puts the signed weight on one input. [InternalObstruction](Subthree/InternalObstruction.lean) uses the pairing theorem of Section 19 to produce a failing internal rank bound. [EqualObstruction](Subthree/EqualObstruction.lean) reduces to an equal split with at least three labels on each side and two contractions having the same nonzero limit.

[CompressedInput](Subthree/CompressedInput.lean), [GroupedSequence](Subthree/GroupedSequence.lean) and [GroupedRows](Subthree/GroupedRows.lean) combine the right slots into one input with controlled energy and Gram moments. The embedding into the common coordinate space preserves the norm. [GroupedCut](Subthree/GroupedCut.lean) identifies every relevant cut as a zero extension. [OrdinaryRanks](Subthree/OrdinaryRanks.lean) and [GroupedRanks](Subthree/GroupedRanks.lean) give the required rank estimates away from the grouped singleton.

[TensorTests](Subthree/TensorTests.lean) combines a small contraction on the grouped coordinate with the projection onto the large eigenvalues of one ordinary covariance. [CompareSingleton](Subthree/CompareSingleton.lean) controls the error from the discarded part. [SingletonTestLimit](Subthree/SingletonTestLimit.lean) applies the unequal-split estimate to the two tests together. [EqualSplit](Subthree/EqualSplit.lean) rules out the remaining obstruction.

## Conditional moments and finite partitions

[GraphCellMoments](Subthree/GraphCellMoments.lean) proves the exponential cell bound in Section 25 for every projected overlap of either graph colour. The threshold can depend on a fixed lower bound for the mass, while the exponent and upper bound are independent of the chosen cell. The same module gives the common bound on the limiting covariance norms.

[PivotCube](Subthree/PivotCube.lean) evaluates the two-pivot mean square using a cubic moment of the dual Gram kernel. [PivotMass](Subthree/PivotMass.lean) and [PivotError](Subthree/PivotError.lean) estimate the two errors at each list length. [PivotFinite](Subthree/PivotFinite.lean) gives a nonasymptotic repeated-pivot estimate. [PivotDomination](Subthree/PivotDomination.lean) applies both signs to every dominated positive semidefinite kernel.

[CellEnergy](Subthree/CellEnergy.lean) and [CellRefinements](Subthree/CellRefinements.lean) prove the refinement identity and construct nested partitions starting from any fixed finite observation. [CellPredictionSquare](Subthree/CellPredictionSquare.lean) and [CellFactorTest](Subthree/CellFactorTest.lean) prove mean-square prediction and convergence against every block test. [CellCauchy](Subthree/CellCauchy.lean) and [CellEstimate](Subthree/CellEstimate.lean) treat Lipschitz functions of the conditional averages.

[CellRare](Subthree/CellRare.lean) handles labels of vanishing limiting mass without deleting any rows. [CellApproximation](Subthree/CellApproximation.lean) transfers prediction of all limiting moments by a Lipschitz model to uniform averaged error on the original finite spaces.

## Gaussian partitions and the distribution of a remainder

[WickEnumeration](Subthree/WickEnumeration.lean) counts perfect matchings of a finite set. [WickOrthogonality](Subthree/WickOrthogonality.lean) computes the inner product with an arbitrary product of pairs. Diffuseness makes all contributions from different pairings vanish. [WickPrediction](Subthree/WickPrediction.lean) and [WickPartitions](Subthree/WickPartitions.lean) derive the Gaussian moment formula on one nested sequence of finite partitions. The prediction error is uniform over bounded weights chosen separately on the cells. [GraphWick](Subthree/GraphWick.lean) chooses the same partitions for both graph colours.

[WickMomentLimit](Subthree/WickMomentLimit.lean) and [WickEven](Subthree/WickEven.lean) give all limiting moments of an entry. [GraphWickGrowth](Subthree/GraphWickGrowth.lean) proves square-root growth of the limiting norms. [WickCompact](Subthree/WickCompact.lean) obtains a single mixing law on a compact interval of variances.

[WickWeak](Subthree/WickWeak.lean) transfers a sequential characteristic function criterion to arbitrary filters. [WickError](Subthree/WickError.lean) bounds the limiting Taylor errors by terms of a convergent exponential series. [WickScale](Subthree/WickScale.lean) identifies the resulting law as the image of a product measure under multiplication by the square root of the variance. [GraphNormalMixture](Subthree/GraphNormalMixture.lean) proves the weak convergence for both scalar remainders along the selected ultrafilter and identifies an ordinary weak limit whenever one exists on the run.

## Products at independent pivots

[RegularTop](Subthree/RegularTop.lean) and [RegularTopModel](Subthree/RegularTopModel.lean) prove the matrix test bounds used in Sections 26, 30 and 31. The tests range over all rectangular contractions of squared Frobenius norm at most the rank budget. [PivotColumnTest](Subthree/PivotColumnTest.lean) controls multiplication by a second independent factor, with a tail estimate using only the fourth and eighth moments of column norms.

[PivotLinearPair](Subthree/PivotLinearPair.lean) shows that a product of linear terms is negligible if each fourth Gram moment times the squared graph power tends to zero. [PivotJoint](Subthree/PivotJoint.lean) proves the product expansion for every fixed tuple length. [PivotJointError](Subthree/PivotJointError.lean) permits the use of the original centered factors when summing their graph actions.

[PivotProductMass](Subthree/PivotProductMass.lean), [PivotLinearAction](Subthree/PivotLinearAction.lean) and [PivotAdditive](Subthree/PivotAdditive.lean) prove the mass, centered score, action and entropy estimates in mean square. [PivotTaylorCost](Subthree/PivotTaylorCost.lean) and [PivotLogLimit](Subthree/PivotLogLimit.lean) give the normalized logarithmic cost on any sequence of tuples meeting the moment and convergence conditions. [PivotLogCost](Subthree/PivotLogCost.lean) proves the estimate in probability. [PivotDominationLimit](Subthree/PivotDominationLimit.lean) transfers the estimates to tuple laws with uniformly bounded density.

## Graph products and finite history prices

[RunPenalty](Subthree/RunPenalty.lean) verifies the active column penalties from the graph hypotheses. [RunNormalized](Subthree/RunNormalized.lean) and [PivotCompression](Subthree/PivotCompression.lean) prove the fourth Gram moment and the column expansion for contractions on the retained rows. [RunRestrictionFactor](Subthree/RunRestrictionFactor.lean) and [RunFactorMatches](Subthree/RunFactorMatches.lean) verify the normalized neighborhood indicator and its entropy and graph action. The constant factor is also implemented.

[RunPivotSuccess](Subthree/RunPivotSuccess.lean) combines the mass, action and charge estimates on the same tuples, including tuple laws of bounded density. [RunCoveredRows](Subthree/RunCoveredRows.lean) and [RunCoveredTuples](Subthree/RunCoveredTuples.lean) pass to bounded tests under the surviving exponential. [PivotHistoryBudget](Subthree/PivotHistoryBudget.lean) proves the exact finite comparison for reweighted columns at the original shifts. [RunRedPayment](Subthree/RunRedPayment.lean) and [RunBluePayment](Subthree/RunBluePayment.lean) verify support and payment on ordered cliques.

[RunFreePower](Subthree/RunFreePower.lean) and [RunCliquePower](Subthree/RunCliquePower.lean) prove the fixed-length product inequalities of Section 32 for factors satisfying the stated score and entropy bounds. [RunOverlapPowers](Subthree/RunOverlapPowers.lean) applies them to the actual graph overlaps and constant factors with no tilt hypothesis. The graph input throughout is a run of the finite counterexample witnesses. 

## From products to rectangles and one sequence of graphs

[CliquePatternSum](Subthree/CliquePatternSum.lean) bounds the size of each pattern class using a maximum monochromatic clique and a biased elementary Ramsey estimate. [CliqueDiffuse](Subthree/CliqueDiffuse.lean) and [RunCliqueFrequency](Subthree/RunCliqueFrequency.lean) give a positive probability for either ordered clique of fixed length, uniformly under bounded density changes on retained rows.

[AverageStability](Subthree/AverageStability.lean) selects a law by a finite energy increment. [AverageCovariance](Subthree/AverageCovariance.lean) uses the two perturbations of a centered function. [AverageIterate](Subthree/AverageIterate.lean) controls the error for every bounded tuple test. [AverageViolation](Subthree/AverageViolation.lean) and [RunAveraging](Subthree/RunAveraging.lean) prove the Section 32 rectangle bound including the clique restriction. This argument avoids a variational maximizer in that section.

[RunRectangleMixed](Subthree/RunRectangleMixed.lean), [RunGraphQuote](Subthree/RunGraphQuote.lean) and [RunGraphPlain](Subthree/RunGraphPlain.lean) verify the diagonal correction and the exact prices for unmasked tests. Both full overlaps together and either single full overlap with its edge condition are unconditional consequences of a graph run. Nonzero regular tests use a factor with the indicated score and entropy bounds.

[ApproximationAlong](Subthree/ApproximationAlong.lean), [ApproximationInputs](Subthree/ApproximationInputs.lean) and [RunUnmaskedLimits](Subthree/RunUnmaskedLimits.lean) pass from finite approximations to one common sequence for the conditional transfer. [RunLimitRepresented](Subthree/RunLimitRepresented.lean) and [RunLimitConclusion](Subthree/RunLimitConclusion.lean) reduce the 2.9921 target to constructing regular tilts and [LimitData](Subthree/RunLimitData.lean) on every listed graph run. This includes the ordered estimates after deleting columns, convergence to a common marked law, and its representation and association properties. These intermediate hypotheses are discharged in the subsequent sections. See [RamseyBound](Subthree/RamseyBound.lean) for the unconditional result.

## Deleting columns and selecting the pivot laws

[RunDeletionTest](Subthree/RunDeletionTest.lean), [RunDeletionSum](Subthree/RunDeletionSum.lean) and [RunDeletionWindows](Subthree/RunDeletionWindows.lean) reduce the estimates for polynomial families of deleted sets to the one-mask bound in Section 33. The argument tracks small atoms and uses the common subsequence machinery from v83. The proof of the single-mask bound follows in the next sections.

[RunMaskedMean](Subthree/RunMaskedMean.lean) and [RunMaskedDeficit](Subthree/RunMaskedDeficit.lean) bound the negative part of the average deleted score under both density restrictions. [RunCandidates](Subthree/RunCandidates.lean) shows how failure of the bound selects masks and initial pivot laws. [RunRegularPlacement](Subthree/RunRegularPlacement.lean) selects a regular pivot law for any prescribed bounded vector family before restricting the row law to high rows.

[EntropyOptimizer](Subthree/EntropyOptimizer.lean) proves the supporting-plane selection principle by maximizing over a closed face of the simplex. [EntropyVariance](Subthree/EntropyVariance.lean) controls centered covariance by finite perturbation. [EntropyTwoBases](Subthree/EntropyTwoBases.lean) compares two spectral decompositions. The entropy difference above the supporting plane pays for the squared Frobenius distance of the shifted square roots. [EntropyRadical](Subthree/EntropyRadical.lean) factors the difference of squares without assuming commutation. [SelectionLemma](Subthree/SelectionLemma.lean) proves Section 35's uniform quadratic test for all sufficiently large powers, with the stated entropy threshold, norm restrictions and error.

[PietschDual](Subthree/PietschDual.lean) uses finite signs and the fourth-moment bound. [PietschDirection](Subthree/PietschDirection.lean) perturbs a maximizing matrix by mixing its Gram matrix with a rank-one matrix. [PietschRestricted](Subthree/PietschRestricted.lean) and [PietschKernel](Subthree/PietschKernel.lean) give the column law and both norm bounds of Section 34, including zero-mass columns.

## Regular pivot laws and the bulk bound

[RunSelectLaws](Subthree/RunSelectLaws.lean) and [RunDeletionWitness](Subthree/RunDeletionWitness.lean) apply the selection theorem of Section 35 to the weight, edge entropy and two column components. Failure of the deleted price supplies a sequence with these laws, including the subsequent high-row restriction. [WitnessSingle](Subthree/WitnessSingle.lean) and [WitnessProbe](Subthree/WitnessProbe.lean) prove the entropy, two energy and one-draw comparison bounds used in Section 37.

[BulkCosine](Subthree/BulkCosine.lean) uses finite signs for the cosine test of Section 36. [BulkQuadratic](Subthree/BulkQuadratic.lean) and [BulkRate](Subthree/BulkRate.lean) give its quantitative application to projected statistics. [BulkCompression](Subthree/BulkCompression.lean) cuts the matrix of row weights. The trace bounds the rank, while the covariance bound and the projection tests control the retained energy and the squared error. [WitnessProjection](Subthree/WitnessProjection.lean) and [WitnessCompression](Subthree/WitnessCompression.lean) verify the hypotheses for either color of the selected graph.

[WitnessExceptions](Subthree/WitnessExceptions.lean) controls the two parts of the mean without normalizing either one. [WitnessCorrection](Subthree/WitnessCorrection.lean) handles the change of square with a single separated product test. [WitnessBulk](Subthree/WitnessBulk.lean) proves the lower bound with the original one-sided cutoff for every column multiplier in [0,1]. Its error vanishes after multiplication by any fixed power of the logarithm. [WitnessCentralMass](Subthree/WitnessCentralMass.lean) bounds the excluded mass.

## Sampling a growing clique

[SamplingClique](Subthree/SamplingClique.lean) constructs a joint law on ordered cliques. Each coordinate has a conditional law determined by its past. [SamplingLength](Subthree/SamplingLength.lean) chooses the ceiling of the squared logarithmic scale for the number of rounds because the finite history bound holds for every length. [SamplingDegree](Subthree/SamplingDegree.lean), [WitnessAtoms](Subthree/WitnessAtoms.lean) and [WitnessSample](Subthree/WitnessSample.lean) check the atom and entropy bounds for this growing sample on a graph sequence.

[SamplingPair](Subthree/SamplingPair.lean) replaces two distinct draws in reverse chronological order. [WitnessCompareOne](Subthree/WitnessCompareOne.lean), [WitnessComparePair](Subthree/WitnessComparePair.lean) and [WitnessCompareLog](Subthree/WitnessCompareLog.lean) establish the one-block, two-block and entropy comparisons of Section 37. [WitnessPairLower](Subthree/WitnessPairLower.lean) combines the pair comparison with the bulk bound of Section 36.

[SamplingConcentration](Subthree/SamplingConcentration.lean) proves a finite exponential tail estimate around the average of the conditional means for any set of distinct sampling times. [WitnessGoodRows](Subthree/WitnessGoodRows.lean) and [WitnessGoodColumns](Subthree/WitnessGoodColumns.lean) bound the expected excluded mass by the thirtieth power of epsilon. [SamplingMixture](Subthree/SamplingMixture.lean) applies the one-sided bounds to a single mixture of successive conditional laws. [WitnessSafe](Subthree/WitnessSafe.lean) proves the joint exceptional estimate. [WitnessIncrementCap](Subthree/WitnessIncrementCap.lean) and [WitnessSmallIncrement](Subthree/WitnessSmallIncrement.lean) give the corresponding pointwise bounds for the product expansion.

## The signed product remainder

[ExpansionCentral](Subthree/ExpansionCentral.lean) and [ExpansionOuter](Subthree/ExpansionOuter.lean) bound the cubic and quadratic tails of a finite product. The latter retains coefficient one on each copy of the negative part of the base. [WitnessMajorant](Subthree/WitnessMajorant.lean) gives the envelope in all three column regimes.

[PatternFactors](Subthree/PatternFactors.lean) normalizes one signed row multiplier per column pattern. [PatternSwitch](Subthree/PatternSwitch.lean) sums the exponential bounds for those tests. [PatternLower](Subthree/PatternLower.lean) then charges the logarithm of the pattern count against the mean absolute envelope. This replaces the auxiliary real integration in Section 38. [WitnessClipped](Subthree/WitnessClipped.lean) checks that even the safety cutoff is determined by the same bits.

[WitnessPatternError](Subthree/WitnessPatternError.lean) compares the exponents 1/20 and −6/100. [PatternRisk](Subthree/PatternRisk.lean) controls exceptional columns under the factorization law. [WitnessRestore](Subthree/WitnessRestore.lean) restores the full remainder on unsafe triples. [WitnessTailLower](Subthree/WitnessTailLower.lean) proves the concluding lower bound of Section 38. [WitnessRemaining](Subthree/WitnessRemaining.lean) replaces the main charge by the mean masked response as needed in Section 39.

## The shorter-clique products

[WitnessShort](Subthree/WitnessShort.lean) constructs the shorter ordered monochromatic clique. [SamplingMark](Subthree/SamplingMark.lean) factors expectations with one pivot observable inserted. [WitnessConditional](Subthree/WitnessConditional.lean) relates the actual products to the block expansion.

[SamplingExclude](Subthree/SamplingExclude.lean) controls restriction to good rows in degrees one and two. [WitnessProductLower](Subthree/WitnessProductLower.lean) combines the four degrees of the expansion. [WitnessExperimentScore](Subthree/WitnessExperimentScore.lean) proves the lower bound on the joint score in Section 39.

[WitnessMassA](Subthree/WitnessMassA.lean) and [WitnessMassAZ](Subthree/WitnessMassAZ.lean) give the two mass estimates. [WitnessMeanSquare](Subthree/WitnessMeanSquare.lean) controls every partial product, and [WitnessColumnAverage](Subthree/WitnessColumnAverage.lean) allows a column observable with bounded mean square. [WitnessRowLog](Subthree/WitnessRowLog.lean) and [WitnessColumnEntropy](Subthree/WitnessColumnEntropy.lean) give the row and column logarithmic estimates. [WitnessRowEntropyUpper](Subthree/WitnessRowEntropyUpper.lean) also bounds the full row entropy for Section 40.

## Deleted graph prices

[RunDeletions](Subthree/RunDeletions.lean) proves `Subthree.Run.deletions` for every graph run. It rules out the witness obtained from failure of any of the deleted prices. This closes the graph argument of Sections 33–40.

[GrowthPadding](Subthree/GrowthPadding.lean) and [GrowthMassTail](Subthree/GrowthMassTail.lean) bound the upper tail of each column mass. [WitnessMassAbsolute](Subthree/WitnessMassAbsolute.lean) gives the weighted absolute deviation. [WitnessActionExcess](Subthree/WitnessActionExcess.lean) controls large positive row actions. [WitnessConversion](Subthree/WitnessConversion.lean), [WitnessGainLower](Subthree/WitnessGainLower.lean) and [WitnessSignedLower](Subthree/WitnessSignedLower.lean) deliver the strict lower estimate.

[WitnessRetained](Subthree/WitnessRetained.lean) uses a common cutoff at the inverse of the number of rounds for the mass deviations and a cutoff of the graph power to the one-hundredth for the sum of absolute actions. [WitnessNetAction](Subthree/WitnessNetAction.lean) gives the lower bound with all normalization costs included. [WitnessHistory](Subthree/WitnessHistory.lean) applies the continuation inequality directly on the graph. [GrowthEntropyBudget](Subthree/GrowthEntropyBudget.lean) handles the row entropy even when no row remains.

[GrowthCharge](Subthree/GrowthCharge.lean) bounds a column charge uniformly by its unnormalized entropy, a constant and an absolute escort score. [WitnessSurcharge](Subthree/WitnessSurcharge.lean) controls the expected score by the mean-square test. [WitnessTwoPrices](Subthree/WitnessTwoPrices.lean) and [WitnessMargin](Subthree/WitnessMargin.lean) give the incompatible upper estimate.

## Common partitions and the mixed projection

[RunWhitenedMoments](Subthree/RunWhitenedMoments.lean) proves `ThreePieces.standardized_partitions`. Given a graph splitting and any regular quadratic array, one hierarchy refining a given starting partition predicts all positive moment tensors for the two normalized blocks. Every positive lower cutoff works on this same hierarchy. The result allows a different bounded signed test on every cell.

[RetentionJoined](Subthree/RetentionJoined.lean), [RetentionDiffuse](Subthree/RetentionDiffuse.lean) and [RetentionIndependent](Subthree/RetentionIndependent.lean) apply the Gaussian partition theorem to a direct sum. The mixed block vanishes by [RetentionSeparation](Subthree/RetentionSeparation.lean) and [RetentionPriorSeparation](Subthree/RetentionPriorSeparation.lean). [RunJointMoments](Subthree/RunJointMoments.lean) uses the graph remainder directly. The bounded coordinate change and the cost of null labels are in [RetentionChangeGaussian](Subthree/RetentionChangeGaussian.lean) and [RetentionDeviationAverage](Subthree/RetentionDeviationAverage.lean).

The construction includes a constant on each cell to absorb the offsets in the quadratic terms. [RetentionCapture](Subthree/RetentionCapture.lean) bounds the squared errors for the linear kernel and for each square. The linear estimate uses the conditional directional variance of discarded coordinates against the original row vector. This avoids a preliminary spectral truncation and does not require a bound on the original dimension. [RetentionPolarBounds](Subthree/RetentionPolarBounds.lean) proves both polar product estimates. [RetentionProjectionSum](Subthree/RetentionProjectionSum.lean), [RetentionProjectionError](Subthree/RetentionProjectionError.lean) and [RetentionProjectionPair](Subthree/RetentionProjectionPair.lean) construct the common projection and prove the weighted identities.

[RunClippedTests](Subthree/RunClippedTests.lean) and [RunProjectionTests](Subthree/RunProjectionTests.lean) give finite sufficient conditions for the tilts. [RetentionTerm](Subthree/RetentionTerm.lean) bounds higher terms under tensor covariance and coefficient hypotheses. [RetentionTransferLimit](Subthree/RetentionTransferLimit.lean) gives the weighted moment transfer for contractions with controlled operator norm.

## Mixed projection estimate in Section 29

[RunMixedHierarchy](Subthree/RunMixedHierarchy.lean) proves `ThreePieces.mixed_hierarchy`. Given any three-piece splitting, any positive accuracy and any initial partition, there is a regular quadratic array and a single positive lower cutoff. On one nested hierarchy refining that partition the projections approximate the entire non-count score in Frobenius norm. All standardized moment estimates and the mean squared polar error estimate hold on this same hierarchy.

[RecoveryFiniteTest](Subthree/RecoveryFiniteTest.lean), [RecoveryPacked](Subthree/RecoveryPacked.lean) and [RecoveryQuadratic](Subthree/RecoveryQuadratic.lean) pass from finitely many generating arrays to the whole quadratic component. [RunRegularCapture](Subthree/RunRegularCapture.lean) incorporates the linear estimate. These bounds hold for every partition after choosing the array and cutoff.

[RecoveryPairings](Subthree/RecoveryPairings.lean) enumerates the fourth-order Wick pairings. [RecoveryFeatureSpace](Subthree/RecoveryFeatureSpace.lean) describes the reference operator on the constant, linear and symmetric square coordinates. [RecoveryEnergy](Subthree/RecoveryEnergy.lean) evaluates the full squared covariance discrepancy. [RecoveryPolarLimit](Subthree/RecoveryPolarLimit.lean) proves convergence from moment orders one, three and four.

[RecoveryChargeBound](Subthree/RecoveryChargeBound.lean) reduces the count part to three conditional cross moments and the polar discrepancy. [RunRecoveryExposure](Subthree/RunRecoveryExposure.lean) proves that all three moments vanish on any fixed cell of positive limiting mass. The proof uses the variance bound, rectangle orthogonality and the square generator for a masked array. [RunCountProjection](Subthree/RunCountProjection.lean) includes the labels of limiting mass zero and sums before refining.

## Coefficients of the mixed projection in Section 29

[RunResponseNear](Subthree/RunResponseNear.lean) and [RunLinearNear](Subthree/RunLinearNear.lean) prove the two mean square estimates in (T-near) on the hierarchy of [RunMixedHierarchy](Subthree/RunMixedHierarchy.lean). The graph limit comes first, then the fine level, then the coarse level. [RunPairMoments](Subthree/RunPairMoments.lean) proves the pair bounds (T-pair) at every fixed fourth multiple of the order, uniformly in the fine level given the coarse one.

[CoarseWick](Subthree/CoarseWick.lean) uses prediction against cell indicators to carry the uniform covariance estimate to each positive tensor order. [CoarseGain](Subthree/CoarseGain.lean) identifies the finite refinement cost with an energy increment. [CoarseFiniteLimit](Subthree/CoarseFiniteLimit.lean) and [CoarseStability](Subthree/CoarseStability.lean) give stabilization, including cells of limiting probability zero. [RunCoarseLimit](Subthree/RunCoarseLimit.lean) applies it to tensors with a graph row as one factor.

The actual response uses an extra constant coordinate to account for centering. [CoarseEstimate](Subthree/CoarseEstimate.lean) combines radial projection, the centering cost and polar substitution. [RunCoefficientLimit](Subthree/RunCoefficientLimit.lean) gives the averaged approximation to the polar images. The second polar substitution in [CoarseFirst](Subthree/CoarseFirst.lean) uses just a fourth-moment estimate on each coefficient block.

[CoarsePowerTest](Subthree/CoarsePowerTest.lean) proves a weaker scalar moment transfer sufficient for this argument by repeated truncation at dyadic scales. [CoarseTwice](Subthree/CoarseTwice.lean) applies it twice. The input exponent may be larger than in Section 9. The normalized pair moments are still uniformly bounded at each fixed order.

## The uniform trace cap in Section 29

[MeanBill](Subthree/MeanBill.lean), [MeanTrial](Subthree/MeanTrial.lean) and [MeanResponse](Subthree/MeanResponse.lean) sharpen the response lemma in Section 16. The coefficient of the large parameter in the entropy estimate uses the actual mean squared length. The maximum length still controls the vanishing errors.

[MaskedResponseIdentity](Subthree/MaskedResponseIdentity.lean) identifies the raw matrix on a coarse cell with a masked quadratic response. Its average squared length is bounded independently of the cell probability. Only the auxiliary regularity estimate in [MaskedResponseFit](Subthree/MaskedResponseFit.lean) depends on that probability. The graph size limit is taken at fixed coarse level.

[RunMixedCone](Subthree/RunMixedCone.lean) proves that one trace cap works over all coarse and fine levels in the hierarchy. For each fixed coarse level the mean square error over columns tends to zero uniformly over the descendants. The proof includes the fine change of coordinates, the radial factor and the zero convention on cells of limiting mass zero. [RunQuadSupport](Subthree/RunQuadSupport.lean) proves the two support identities, symmetry and the norm bounds. [RunTracePairs](Subthree/RunTracePairs.lean) gives the absolute trace pair bound at all natural orders.

## Weighted moments in Section 30

[RunWeightedPolynomial](Subthree/RunWeightedPolynomial.lean) gives (T-weighted) at each fixed ancestor level. The input is a finite family of products of the measurements, with uniformly bounded coefficients that can vary by cell and column. The row weight may be signed and vary by cell. The comparison is to integrals against independent standard normals. [RunStandardMeasurement](Subthree/RunStandardMeasurement.lean) identifies those measurements, and [RunMeasuredFirst](Subthree/RunMeasuredFirst.lean) identifies the first-order term, including its sign.

[LikelihoodForm](Subthree/LikelihoodForm.lean) and [LikelihoodProduct](Subthree/LikelihoodProduct.lean) track the operator bounds of contractions of the column tensor products. [LikelihoodPowers](Subthree/LikelihoodPowers.lean) uses a retained projection at each multiplication. [RunLikelihoodTensor](Subthree/RunLikelihoodTensor.lean) applies the graph estimates for the deviations and the two coefficient blocks.

[LikelihoodMatchingBijection](Subthree/LikelihoodMatchingBijection.lean) identifies coordinate-preserving pairings with independent pairings of the slots reading each coordinate. [LikelihoodNormalTensor](Subthree/LikelihoodNormalTensor.lean) uses the scalar normal moments and the resulting count. [LikelihoodReferenceLaw](Subthree/LikelihoodReferenceLaw.lean) realizes the Gaussian predictions. The linear extension of the integral is used only with observables proved integrable in [RunMeasurementIntegral](Subthree/RunMeasurementIntegral.lean).

## Higher Wick terms in Section 30

[RunInvisible](Subthree/RunInvisible.lean) proves the graph estimate for each fixed bidegree with sum at least two. [RunHigherTest](Subthree/RunHigherTest.lean) reduces the estimate to a finite expansion of the row polynomial, an operator bound on the rescaled Gaussian second moment, and the two column moment bounds. [ChaosSecondLimit](Subthree/ChaosSecondLimit.lean) transfers the second moment uniformly over the expansions using the standardized cell hierarchy.

[ChaosConvolution](Subthree/ChaosConvolution.lean) proves the matching convolution by coloring pairs. [ChaosWickCross](Subthree/ChaosWickCross.lean) applies it to the expectation of two Wick products. [ChaosPermutationWeight](Subthree/ChaosPermutationWeight.lean) identifies surviving matches with permutations. [ChaosCovarianceOperator](Subthree/ChaosCovarianceOperator.lean) gives an operator bound even for an injective restriction of the coordinates.

[ChaosMixedReference](Subthree/ChaosMixedReference.lean) proves the covariance estimate for the two blocks with different normalizations. [ChaosMixedExpansion](Subthree/ChaosMixedExpansion.lean) supplies the finite expansion from a uniform Frobenius bound.

## Scalar likelihood and graph projection in Section 30

[WickPartialBijection](Subthree/WickPartialBijection.lean) and [WickPartialSum](Subthree/WickPartialSum.lean) express the Wick polynomial as a sum over involutions. [WickPartialRecursion](Subthree/WickPartialRecursion.lean) removes a singleton or a prescribed pair. [WickLinearHermite](Subthree/WickLinearHermite.lean) derives the scalar Hermite recurrence.

[WickMatrixRec](Subthree/WickMatrixRec.lean) gives the recursions with one or two uncontracted matrix slots. Each matrix factor supplies two identical terms. [WickPowerProbes](Subthree/WickPowerProbes.lean) tests these recursions against matrix powers. [WickSlopeSum](Subthree/WickSlopeSum.lean) derives the recurrence from the formal logarithmic derivative, with zero coefficient on the uncentered first trace. [WickScalarCoefficient](Subthree/WickScalarCoefficient.lean) proves the scalar identity for each bidegree.

[RunWickCoefficient](Subthree/RunWickCoefficient.lean) specializes to graph cells and columns. [RunLikelihoodCut](Subthree/RunLikelihoodCut.lean) shows that every fixed truncation of positive degree passes the projection estimate before clipping.

## Fixed polynomial moments and clipping in Section 30

[LikelihoodPolyTruncation](Subthree/LikelihoodPolyTruncation.lean) proves the finite polynomial representation and [LikelihoodParameterBox](Subthree/LikelihoodParameterBox.lean) gives a compact set of coefficient parameters that excludes the uncentered first trace. [RunLikelihoodTransfer](Subthree/RunLikelihoodTransfer.lean) proves weighted transfer for every fixed power of the truncation.

[LikelihoodSquareTransform](Subthree/LikelihoodSquareTransform.lean) computes the Gaussian exponential integral for centered squares. [LikelihoodReadings](Subthree/LikelihoodReadings.lean) supplies dimension independent exponential estimates on each coordinate. [RunLikelihoodMoments](Subthree/RunLikelihoodMoments.lean) bounds every fixed even graph moment, including the fourth moment needed in [RunBoundedAverages](Subthree/RunBoundedAverages.lean).

[RunBoundedReduction](Subthree/RunBoundedReduction.lean) chooses an auxiliary cutoff after the truncation degree to pass from bounded tests to polynomial tests. [RunReferenceTilts](Subthree/RunReferenceTilts.lean) reduces the regular graph tilts to comparison for bounded continuous tests and estimates of the Gaussian reference excess.

## Bounded continuous comparison in Section 30

[LikelihoodEnvelope](Subthree/LikelihoodEnvelope.lean) and [LikelihoodMultiplierContinuous](Subthree/LikelihoodMultiplierContinuous.lean) give polynomial approximations with pointwise error bounds and uniformly small Gaussian expectations. [LikelihoodSineBudget](Subthree/LikelihoodSineBudget.lean) and [LikelihoodSineMultiplier](Subthree/LikelihoodSineMultiplier.lean) control a sine of each measurement by Taylor polynomials. On a fixed box a small frequency and the inverse sine recover each measurement exactly. [LikelihoodBoundedApprox](Subthree/LikelihoodBoundedApprox.lean) controls the discarded tails.

[RunBoundedTransfer](Subthree/RunBoundedTransfer.lean) proves weighted comparison for bounded continuous transforms of any fixed measurement polynomial. [RunPositiveTransfer](Subthree/RunPositiveTransfer.lean) extends this to the positive part by a second moment estimate.

[RunGaussianCriterion](Subthree/RunGaussianCriterion.lean) reduces regular tilts to the Gaussian reference estimates.

## Gaussian support inequalities and the spectral interval in Section 30

[RunPowerScore](Subthree/RunPowerScore.lean) pairs a negative centered quadratic measurement with the coefficient column to recover the next trace power. [RunSupportLimit](Subthree/RunSupportLimit.lean) derives the averaged Gaussian support inequality for all fixed affine scores from the graph edge bound and the positive part comparison.

[RunTypicalGaps](Subthree/RunTypicalGaps.lean) places these inequalities on a common filter of reference samples. [RunTypicalSpectrum](Subthree/RunTypicalSpectrum.lean) controls negative spectral energy. [RunTypicalUpper](Subthree/RunTypicalUpper.lean) applies even powers to bound the largest eigenvalue, and [RunTypicalClamp](Subthree/RunTypicalClamp.lean) proves convergence in probability of the Frobenius distance to the clamped matrix.

[RunTypicalTilts](Subthree/RunTypicalTilts.lean) reduces regular tilts to the Gaussian estimates on typical samples.

## Regular price on typical clamped spectra in Section 30

[LikelihoodStablePoly](Subthree/LikelihoodStablePoly.lean) proves stability in mean absolute error for every fixed measurement polynomial when the spectrum is clamped. [LikelihoodApproachLimit](Subthree/LikelihoodApproachLimit.lean) transfers the bounded continuous tests and positive parts.

[RunPriceDirection](Subthree/RunPriceDirection.lean) and [LikelihoodCompactShifts](Subthree/LikelihoodCompactShifts.lean) test a finite geometric truncation of the price gradient with any shift in a bounded interval. [LikelihoodSelectionPrice](Subthree/LikelihoodSelectionPrice.lean) proves that the selector pays for its positive quadratic responses. [LikelihoodRampChoice](Subthree/LikelihoodRampChoice.lean) constructs such a selector of the right mass. The [finite direction criterion](Subthree/LikelihoodGapToPrice.lean) controls its error by the geometric tail times squared Frobenius norm.

[RunTypicalPrice](Subthree/RunTypicalPrice.lean) bounds the price on the clamped reference samples. [RunUniformGaussian](Subthree/RunUniformGaussian.lean) reduces the regular tilts to a uniform approximation estimate on finite standard Gaussian spaces with bounded parameters.

## Regular tilts for every graph run in Section 30

[LikelihoodExactDensity](Subthree/LikelihoodExactDensity.lean) computes normalization and entropy of the translated and rescaled Gaussian measure. [LikelihoodDensityMoments](Subthree/LikelihoodDensityMoments.lean) controls its moments uniformly in dimension. [LikelihoodSquaredUniform](Subthree/LikelihoodSquaredUniform.lean) reduces the clipped tests and prices to mean square approximation.

[LikelihoodTaylorEnergy](Subthree/LikelihoodTaylorEnergy.lean) bounds the error of a Taylor sum by an average on a larger circle. [LikelihoodDiskBound](Subthree/LikelihoodDiskBound.lean) controls that average for the analytic extension of the Gaussian density. [LikelihoodCovarianceSeries](Subthree/LikelihoodCovarianceSeries.lean) and [LikelihoodHermiteSeries](Subthree/LikelihoodHermiteSeries.lean) identify its two factors by their coefficient recursions.

[LikelihoodGaussianVerified](Subthree/LikelihoodGaussianVerified.lean) matches every coefficient with the Wick expansion and proves the uniform estimate. [RunRegularTilts](Subthree/RunRegularTilts.lean) obtains the regular tilts for both colours for any three-way decomposition of a graph run.

## The three prices and the rectangular cumulant formula in Sections 26 and 27

[RunThreePrices](Subthree/RunThreePrices.lean) obtains the unmasked rectangle bounds under a single split. For the final implication it suffices to construct the joint limit data using the regular part of this split.

[RootedExpansion](Subthree/RootedExpansion.lean) decomposes any labelled tensor according to the primitive block containing a specified slot. [RootedConvergence](Subthree/RootedConvergence.lean) and [RootedRecovery](Subthree/RootedRecovery.lean) prove norm convergence of predicted outer products and identify their action on product tests. This uses a bounded covariance energy and works over all finite observations ordered by refinement.

[RootedResolution](Subthree/RootedResolution.lean) identifies each block projection of a moment. [RootedMixedMoment](Subthree/RootedMixedMoment.lean) gives the resulting mixed moment recursion in the limit on every fixed rectangle. [RootedSuppression](Subthree/RootedSuppression.lean) shows the primitive kernel vanishes on every cell under the growth criterion. This includes the case of three or more slots with square-root growth and the other slots with linear growth.

## The conditional moment recursion on the row observations in Section 27

[RootedTableBounds](Subthree/RootedTableBounds.lean) and [RootedStrongFormula](Subthree/RootedStrongFormula.lean) strengthen the rectangle identities to vanishing mean absolute error. [RootedUniversalSequence](Subthree/RootedUniversalSequence.lean) gives one nested sequence meeting the requirements for countably many labelled arrays and arbitrary additional row observations. The estimates persist after further refinement.

[RootedTrajectoryError](Subthree/RootedTrajectoryError.lean) and [RootedAtomLimit](Subthree/RootedAtomLimit.lean) recover a limiting moment on the pair of types and prove the integral identity on every finite pair of labels. [RootedJointTests](Subthree/RootedJointTests.lean) proves the recursion simultaneously almost everywhere for any realization of the prescribed observation paths. [RootedPathSuppression](Subthree/RootedPathSuppression.lean) gives the strict growth and three-slot vanishing criteria there.

## A probability space for the row observations

[LoebSaturation](Subthree/LoebSaturation.lean) and [LoebCover](Subthree/LoebCover.lean) prove that every countable cover of an internal event by internal events has a finite subcover. [LoebLaw](Subthree/LoebLaw.lean) constructs a probability measure on sequences of graph samples. Its probability for each internal event is the ultralimit of the corresponding graph probabilities. [LoebLabelIntegral](Subthree/LoebLabelIntegral.lean) integrates finite observations exactly.

[LoebCodes](Subthree/LoebCodes.lean) gives a countable generating algebra for the pair of row types. [LoebTrajectory](Subthree/LoebTrajectory.lean) constructs the observation paths, and [LoebAtomTest](Subthree/LoebAtomTest.lean) proves uniqueness of integrable functions from their integrals over pairs of labels.

[LoebSimultaneous](Subthree/LoebSimultaneous.lean) realizes the rooted recursion for a countable family of tests. [LoebCondition](Subthree/LoebCondition.lean) and [LoebIdentify](Subthree/LoebIdentify.lean) identify the conditional moments of a standard Borel observation whenever it has the required rectangle integrals.

## Sample limits for unbounded graph observables

[LoebTight](Subthree/LoebTight.lean) proves that tightness implies an almost surely finite sample limit. [LoebGrid](Subthree/LoebGrid.lean) and [LoebFirst](Subthree/LoebFirst.lean) give finite approximations and integrability. [LoebIntegral](Subthree/LoebIntegral.lean) and [LoebRestricted](Subthree/LoebRestricted.lean) pass graph averages to integrals on every internal event under a uniform second moment bound along the ultrafilter.

[LoebEntries](Subthree/LoebEntries.lean) proves this bound for finite products of rectangular Gram entries by doubling the slots. [LoebAllWords](Subthree/LoebAllWords.lean) identifies the conditional moments of all finite words from one countable family, including repetitions, and gives their rooted recursions on a common full set. [LoebJoint](Subthree/LoebJoint.lean) constructs the corresponding law and includes additional row observations via [LoebRowLimit](Subthree/LoebRowLimit.lean).

## Unmasked tests and the covariance field in Sections 49–53

[RunLoebBatch](Subthree/RunLoebBatch.lean) constructs the actual batch of frame rectangles for each finite label event. [RunLoebLimits](Subthree/RunLoebLimits.lean) proves the ordinary hit and mass limits for a joint observation of the four scores and the common edge colour. [RunOutcomePlain](Subthree/RunOutcomePlain.lean) builds this observation from the graph sequence and permits additional observations on the same sample.

[RunFramePair](Subthree/RunFramePair.lean) identifies the pairing of the two Gram factors of the Gaussian part. [RunConditionalPair](Subthree/RunConditionalPair.lean) and [RunJointFields](Subthree/RunJointFields.lean) identify its limit with the mean of the conditional cross moment. The mean is nonnegative.

[RunJointConclusion](Subthree/RunJointConclusion.lean) gives the conditional implication to the stated bound. [RunJointMarks](Subthree/RunJointMarks.lean) specifies the conditions on the common sample.

## Conditional cumulants and joint Gaussianity in Sections 27 and 50

[RootedRenameCell](Subthree/RootedRenameCell.lean) and [RootedRenamePath](Subthree/RootedRenamePath.lean) prove invariance under permutations and changes of finite indexing set. [RootedEmptyPath](Subthree/RootedEmptyPath.lean) handles empty products on almost every path. [LoebCumulantIdentity](Subthree/LoebCumulantIdentity.lean) identifies the projected tensor term with the cumulant defined by the conditional law alone. [LoebVanishing](Subthree/LoebVanishing.lean) gives the growth and three-slot criteria for its vanishing.

[LoebWickStep](Subthree/LoebWickStep.lean) derives the two-step Gaussian moment recursion for all finite linear combinations. [LoebNormalLaw](Subthree/LoebNormalLaw.lean) identifies the characteristic function, including zero variance. [RunConditionalGaussian](Subthree/RunConditionalGaussian.lean) proves conditional joint normality of the two Gaussian remainders, with a nonnegative average cross moment, on the same probability space that carries the scores.

## Conditional centring, orthogonality and association in Sections 50 and 53

[RunReadParts](Subthree/RunReadParts.lean) identifies the other two projected pieces on the same outcome. [RunAllCentered](Subthree/RunAllCentered.lean) proves conditional centring of all components for any nested row labels. [RunPairOrthogonal](Subthree/RunPairOrthogonal.lean) proves the zero cross moments between components for both colours using the finite rectangle estimates.

[LoebNormalAssociation](Subthree/LoebNormalAssociation.lean) proves association of two jointly centred normal observables of nonnegative covariance, including the degenerate case. [LoebAssociatedSum](Subthree/LoebAssociatedSum.lean) proves closure under independent addition. [LoebRayAssociation](Subthree/LoebRayAssociation.lean) extends sublevel comparisons to all increasing nonnegative tests. [LoebLowerLimit](Subthree/LoebLowerLimit.lean) and [LoebLowerConvergence](Subthree/LoebLowerConvergence.lean) prove stability under convergence in probability.

[RunAssociationLimit](Subthree/RunAssociationLimit.lean) applies these results on the graph sample.

## Independence of finite Gaussian blocks and reduction to exponential tests in Sections 50 and 53

[LoebLinearCov](Subthree/LoebLinearCov.lean) proves independence of Gaussian blocks when every cross moment vanishes. [LoebIndependentLimit](Subthree/LoebIndependentLimit.lean) proves stability of independence under convergence in probability. [LoebSquareFree](Subthree/LoebSquareFree.lean) and [RunFiniteCorrelation](Subthree/RunFiniteCorrelation.lean) reduce the graph association field to approximation by Gaussian sums of squares on orthogonal blocks and correlation of their sublevel events.

[LoebBoxCorrelation](Subthree/LoebBoxCorrelation.lean) approximates each quadratic sublevel set by decreasing intersections of finitely many slabs. [LoebSlabLimit](Subthree/LoebSlabLimit.lean) constructs bounded finite exponential sums converging to each slab indicator even at equality. [LoebFiniteTests](Subthree/LoebFiniteTests.lean) proves that the corresponding test inequality suffices for the required Gaussian correlation, with no nonsingularity condition.

## Gaussian correlation for sums of squares in Section 53

[LoebGaussianDet](Subthree/LoebGaussianDet.lean) proves the determinant identity for any finite centred Gaussian family, allowing zero variances and singular covariance. [LoebPrincipalMinors](Subthree/LoebPrincipalMinors.lean) expands the determinant with a separate nonnegative rate for each coordinate. [LoebBlockSegment](Subthree/LoebBlockSegment.lean) proves that every principal determinant decreases as the cross covariances are scaled from zero to their original values.

[LoebLaplacePower](Subthree/LoebLaplacePower.lean) proves the required sign after inserting the rates and cubing the Laplace transform. [LoebInterpolationSlope](Subthree/LoebInterpolationSlope.lean) and [LoebSweepEnds](Subthree/LoebSweepEnds.lean) then compare the expected products of the finite tests at the two endpoints. Together these prove the Gaussian box inequality and correlation of two sums of squares. [LoebQuadraticAssociation](Subthree/LoebQuadraticAssociation.lean) extends this result to the probability limits.

[RunQuadraticAssociation](Subthree/RunQuadraticAssociation.lean) applies the comparison to a graph sample with the quadratic representation proved below.

## Finite marginal spectra in Section 50

[LoebAtomMoments](Subthree/LoebAtomMoments.lean) identifies the exponential and second moments of a centred Gaussian square. [LoebCenteredRotation](Subthree/LoebCenteredRotation.lean) diagonalizes a sum of squares, preserving its value and centring. [LoebProjectedAtoms](Subthree/LoebProjectedAtoms.lean) gives the spectral formulas for the finite approximations, including the independent Gaussian summand. Passing those formulas to the limit is the next spectral step.

## Conditional spectral laws and positive quadratic approximation in Section 50

[LoebSpectrumLimit](Subthree/LoebSpectrumLimit.lean) proves that a centred square-integrable limit in probability of the finite spectral laws has the required spectrum when the second moments converge. Ordered coefficients retain their square budget. The cubic remainder of the logarithm is summable uniformly in the tail, so any lost variance enters the Gaussian term. [LoebTransformLaw](Subthree/LoebTransformLaw.lean) identifies the exponential integral below the pole. [LoebSpectrumPole](Subthree/LoebSpectrumPole.lean) gives divergence above it. [RunRegularComparison](Subthree/RunRegularComparison.lean) derives both spectra and association from the same conditional approximations.

[LoebGramFactor](Subthree/LoebGramFactor.lean), [LoebWickCross](Subthree/LoebWickCross.lean) and [LoebSquareBest](Subthree/LoebSquareBest.lean) give a finite-dimensional alternative to diagonalizing a limiting operator. For a finite Gaussian block with covariance G, the matrix B of half the tested moments is positive semidefinite and vanishes on the kernel of G. Write B as (CG)ᵀ(CG). The centred sum of squares of the transformed block has exactly the target pairings with every square by the fourth moment identity. Its residual is orthogonal to constants and every signed square sum on the block. [LoebSquareBlocks](Subthree/LoebSquareBlocks.lean) treats both colours jointly.

[RunSquareRecipes](Subthree/RunSquareRecipes.lean) extracts a countable family from the actual graph kernels. [LoebFibreLimit](Subthree/LoebFibreLimit.lean) and [RunSquareLimit](Subthree/RunSquareLimit.lean) disintegrate the mean-square errors. On a sample retaining the entries and their row masks, [RunRecipeComparison](Subthree/RunRecipeComparison.lean) reduces the regular fields to the prepared Gaussian remainder, joint Gaussianity, zero cross moments with the entries, and positivity of the square tests.

## Joint Gaussian approximation and both regular fields on the graph sample in Sections 49, 50 and 53

[RunRecipeLevels](Subthree/RunRecipeLevels.lean) and [RunRecipeSample](Subthree/RunRecipeSample.lean) keep every selected entry on the original draw and all offsets on the two types. [RunRecipeGaussian](Subthree/RunRecipeGaussian.lean) obtains the full joint Gaussian law on each conditional space outside a null set. [RunRecipeOrthogonal](Subthree/RunRecipeOrthogonal.lean) uses the operator bound on each rectangle for all Gaussian cross moments.

[RunEntryForm](Subthree/RunEntryForm.lean) realizes arbitrary finite real combinations by packing pairs of generator arrays. [RunProjectedSign](Subthree/RunProjectedSign.lean) identifies their square pairing with that of the original score by the orthogonal projection formula. Thus this sign step does not require independence from the counts. [RunRecipeTests](Subthree/RunRecipeTests.lean) passes the rectangle inequalities to the conditional laws and uses rational density to avoid uncountably many exceptional sets.

[RunRegularRealization](Subthree/RunRegularRealization.lean) proves both marginal spectra and association at nonnegative covariance while retaining arbitrary additional countable tests, levels and standard Borel observations. [RunProcessConclusion](Subthree/RunProcessConclusion.lean) reduces the bound to [ProcessConstruction](Subthree/RunProcessConstruction.lean). The later sections verify the process laws and reduce the remaining graph bounds to the ordered deletion tests.

## Separated words and conditional prediction in Sections 41–44

[LineRefresh](Subthree/LineRefresh.lean) and [LineYield](Subthree/LineYield.lean) bound collisions by resampling a single cell of a message. Summing the predicted weights and capping each label at one avoids extra prediction randomness. [LineCount](Subthree/LineCount.lean) gives the quantitative inequality for any batch width with twice its d-th power at most n. The proof uses exponential moments and the finite message alphabet. [LineThreshold](Subthree/LineThreshold.lean) takes a polylogarithmic width, sufficient for a bound tending to zero after multiplication by n times the next threshold.

[HeavyMinimal](Subthree/HeavyMinimal.lean) applies that estimate to the first crossing of a joint frequency threshold. [HeavySchwarz](Subthree/HeavySchwarz.lean) controls the cost of an extension by the square root of the previous squared mass times a moment bound. [HeavySeparation](Subthree/HeavySeparation.lean) proves the separated estimate for every fixed order at least two, and the unrestricted version for predictions. [HeavyPrediction](Subthree/HeavyPrediction.lean) proves the vanishing sum of squared mean errors in Section 44.

## Reading the predictions from row types in Section 45

[SampleColumn](Subthree/SampleColumn.lean) fills each column to a probability density with a constant offset. The proof uses repeated draws on the original space. [SampleLikelihoodTail](Subthree/SampleLikelihoodTail.lean) controls the likelihood removed by truncation using one second moment. [SamplePosterior](Subthree/SamplePosterior.lean) uses the fractional list estimate on the remaining coefficients. [SampleBox](Subthree/SampleBox.lean) controls the bias by the four-cycle average of a bounded test. Together these give [SampleBound](Subthree/SampleBound.lean) and [SampleLimit](Subthree/SampleLimit.lean), with the number of draws fixed before taking the graph limit.

[SampleCriterion](Subthree/SampleCriterion.lean) minimizes the limiting squared error over tables of two finite row labels. Two possible improvements suffice. Adding one bit per row detects a positive four-cycle average. Moving the table towards zero tests the sign of the residual pairing. [SampleCompactness](Subthree/SampleCompactness.lean) thus gives the finite table approximation, also for distinct row laws. [SamplePrediction](Subthree/SamplePrediction.lean) makes predictions from any small partitions measurable in the joint limit using a countable list of levels, with the freedom to refine those levels further.

## Conditional moments of admissible selections in Section 46

[WordRectangle](Subthree/WordRectangle.lean) and [WordMixedCost](Subthree/WordMixedCost.lean) bound the error against separate tests of the two rows. The permitted words must satisfy separation on each list. The forbidden ordered pairs need only have total cardinality of order at most the cube of the size parameter. [WordMass](Subthree/WordMass.lean) bounds the omitted terms by counting violations below the frequency cutoff and bounding the mass above it.

[WordFirstMoment](Subthree/WordFirstMoment.lean) identifies the conditional mean of an ordinary count without any separation requirement. [WordReady](Subthree/WordReady.lean) chooses countably many row levels for each pair of lists. Given levels refining these, [WordFactorization](Subthree/WordFactorization.lean) identifies the conditional mean of the admissible ordered count with the product of the conditional means of the individual counts. Every slot may use its own class of labels. The statement applies to any joint realization of the limits.

## Grouping the matches in Section 47

[ClusterRelation](Subthree/ClusterRelation.lean) checks the hypotheses of conditional factorization for the relation that excludes adjacent and identical positions. [ClusterEnergy](Subthree/ClusterEnergy.lean) truncates the sum of squared joint frequencies in each row of the graph. This bounds the stage neighbourhoods. [ClusterMissingBound](Subthree/ClusterMissingBound.lean) charges each missed edge to the larger of its two squared frequencies in the intermediate range. [ClusterPathBound](Subthree/ClusterPathBound.lean) excludes unlinked matched endpoints with a common retained neighbour. [ClusterAlmostSure](Subthree/ClusterAlmostSure.lean) shows that almost every row pair has the exact clique partition at all sufficiently fine stages.

[ClusterTablesRun](Subthree/ClusterTablesRun.lean) makes a pair of separate finite pattern tests into a pair of lists. Copies remain subject to the exclusions for their original positions. [ClusterStable](Subthree/ClusterStable.lean) shows that any predicate of a position and its matched neighbourhood is counted correctly at all sufficiently fine stages. All these counts are bounded by the original total count.

## Mixed factorial moments of the group counts in Sections 47–48

[GroupProduct](Subthree/GroupProduct.lean) passes the product formula to the limit of the stage counts on each conditional sample. [GroupFactor](Subthree/GroupFactor.lean) removes the extra observations used for this step. The dominating variables are powers of the original total count.

[GroupCardinality](Subthree/GroupCardinality.lean) counts selections as a product of falling factorials. [GroupSeparated](Subthree/GroupSeparated.lean) checks that different first positions are always mutually admissible. [GroupPartition](Subthree/GroupPartition.lean) proves that their neighbourhoods partition the matches on the clique event. [GroupConstruction](Subthree/GroupConstruction.lean) gives a conditional factorial law on a common full set of fibres for every countable set of marks. The marks can be any fixed functions of the sets of positions within a group. [GroupLaw](Subthree/GroupLaw.lean) applies the identity to a larger joint observation.

## Conditional Poisson laws and compatible observations in Section 48

[PointInversion](Subthree/PointInversion.lean) recovers point probabilities by an absolutely integrable series of shifted falling factorials. [PointInsert](Subthree/PointInsert.lean) replaces one coordinate at a time in a mixed test. [PointLaw](Subthree/PointLaw.lean) proves independence and the Poisson mass formula, including at zero intensity. [PointLaplace](Subthree/PointLaplace.lean) treats arbitrary real coefficients on any finite set of marks.

[PrefixFamily](Subthree/PrefixFamily.lean) concatenates the first finitely many binary lists. [PrefixCoherence](Subthree/PrefixCoherence.lean) shows that enlarging the prefix preserves the number assigned to every earlier group and truncates later groups to zero. [PrefixHistory](Subthree/PrefixHistory.lean) records every finite list of marks exactly on one probability space. [PrefixFibre](Subthree/PrefixFibre.lean) proves conditional independence and Poisson laws at every prefix on the same full set of type pairs. [PrefixRead](Subthree/PrefixRead.lean) recovers the original count observables by summing the mark coordinates. [PrefixValid](Subthree/PrefixValid.lean) proves compatibility and finite mean group counts under the conditional laws.

## Intensity and ordered marked windows in Sections 48 and 51

[PathTrack](Subthree/PathTrack.lean) constructs infinite marks by following the groups. [PathIntensity](Subthree/PathIntensity.lean) sums the laws of these tracks away from zero. [PathFinite](Subthree/PathFinite.lean) proves that this measure is finite on each prefix and sigma finite globally. [PathLaw](Subthree/PathLaw.lean) applies the construction to the conditional laws of the graph observations.

[PathPermutation](Subthree/PathPermutation.lean) enumerates distinct positions while retaining all multiplicities of equal marks. [PathAttached](Subthree/PathAttached.lean) constructs the joint measure on the original outcome and each ordered tuple. [PathBoxProduct](Subthree/PathBoxProduct.lean) identifies its mark marginal on every prefix by evaluating all finite specifications. [PathRestriction](Subthree/PathRestriction.lean) extends the result to every measurable selection inside a prefix. [PathCounts](Subthree/PathCounts.lean) obtains the unweighted factorial identities in the comparison theorem. [PathSigned](Subthree/PathSigned.lean) gives the first moment identity, and [PathMoments](Subthree/PathMoments.lean) proves integrability of the mark coordinates and their squares on almost every fibre.

## Compensated sums and common windows in Sections 51–53

[PointIsometry](Subthree/PointIsometry.lean) uses the product marginal to compute the variance of a compensated sum. [PointDistance](Subthree/PointDistance.lean) proves the distance identity for two jumps supported on different prefixes. [PointRepresentation](Subthree/PointRepresentation.lean) constructs the same measurable jump on all fibres where a given sequence of compensated approximations has sufficiently fast convergence. [PointApproximate](Subthree/PointApproximate.lean) allows arbitrary increasing cutoffs that capture each mark. [PointExhaustion](Subthree/PointExhaustion.lean) selects a common increasing subsequence on which both represented scores are recovered almost surely.

[PointRemoval](Subthree/PointRemoval.lean) derives the two Poisson mixture equations from a removal identity using the same raw score law in each term of the mixture. [RunPathCenter](Subthree/RunPathCenter.lean) proves centring of the deleted scores on the graph sample. [RunPathProcess](Subthree/RunPathProcess.lean) assembles the process from the jump data and three remaining conditions on the specified windows.

## Insertion and the ordered removal identity in Sections 51–53

[MeckeArray](Subthree/MeckeArray.lean) and [MeckeRegular](Subthree/MeckeRegular.lean) derive factorial bias for the entire array of counts, retaining an independent regular variable. [MeckeMatching](Subthree/MeckeMatching.lean) computes the multiplicities for repeated marks. [MeckeEvents](Subthree/MeckeEvents.lean) and [MeckeEvaluation](Subthree/MeckeEvaluation.lean) show how finite reports determine the configuration law and reveal arbitrary local counts.

[MeckeLaw](Subthree/MeckeLaw.lean) and [MeckeWindow](Subthree/MeckeWindow.lean) prove the ordered insertion formula, including the distinguished tuple. [MeckeTransfer](Subthree/MeckeTransfer.lean) extends this to both represented compensated scores. [MeckeRemoval](Subthree/MeckeRemoval.lean) proves the ordered removal identity for every measurable window whenever the regular pair is independent of each prefix array and both jump representations hold.

## Window independence and the graph count approximation in Sections 49–52

[WindowIndependence](Subthree/WindowIndependence.lean) sums the fixed-population identities. [WindowJoint](Subthree/WindowJoint.lean) proves cancellation of all selected contributions in the outside errors. [WindowFree](Subthree/WindowFree.lean) and [RunPathIndependent](Subthree/RunPathIndependent.lean) obtain both window independence and removal from independence of the regular pair and each array of prefix counts.

[CountSpan](Subthree/CountSpan.lean) turns a graph count approximation into signed terms using binary lists. [CountIntensity](Subthree/CountIntensity.lean) identifies each prediction with the integral of the corresponding coordinate. [CountRate](Subthree/CountRate.lean) and [CountRepresentation](Subthree/CountRepresentation.lean) obtain one signed mark function per colour, with simultaneous conditional representations. [RunCountActive](Subthree/RunCountActive.lean) settles the inactive colour. [RunCountSample](Subthree/RunCountSample.lean) constructs the signed representation on the enlarged graph sample.

## Gaussian tilts and independence in Section 50

[BiasFirst](Subthree/BiasFirst.lean) bounds the tilted first moment using all exponential moments of the nonnegative variable and the Gaussian weight's second moment. [BiasFlat](Subthree/BiasFlat.lean) uses that bound and comparison of consecutive moments to prove rigidity. [BiasTransform](Subthree/BiasTransform.lean) and [BiasFactor](Subthree/BiasFactor.lean) turn the mixed cumulant recurrence into factorization of joint exponential moments. [BiasIndependent](Subthree/BiasIndependent.lean) proves independence for this scalar pair.

[BiasEncoding](Subthree/BiasEncoding.lean) recovers any finite vector of counts from one positive linear combination. [BiasBlocks](Subthree/BiasBlocks.lean) and [BiasLimit](Subthree/BiasLimit.lean) pass to all counts and the limit of the regular approximations. [RunPrefixIndependence](Subthree/RunPrefixIndependence.lean) applies this to the common graph sample. [BiasRename](Subthree/BiasRename.lean) proves invariance of cumulants under renaming the slots.

## Independence for the graph count approximation in Section 50

[BiasRootMoment](Subthree/BiasRootMoment.lean) counts all choices of the block containing one count slot. [BiasImageLaw](Subthree/BiasImageLaw.lean) proves multilinearity and [BiasJointRecursion](Subthree/BiasJointRecursion.lean) derives the joint recursions from vanishing of cumulants with three or more Gaussian slots.

[LoebMixedStage](Subthree/LoebMixedStage.lean) proves the vanishing at a fixed stage. [ListGramMoments](Subthree/ListGramMoments.lean) and [ListStageSides](Subthree/ListStageSides.lean) give the growth bounds and identify the stage counts. [ListStageLimit](Subthree/ListStageLimit.lean) uses eventual agreement and the total match count to pass to the conditional laws on the original sample. [PrefixJointTests](Subthree/PrefixJointTests.lean) covers every prefix at once.

[RunCountCumulants](Subthree/RunCountCumulants.lean) proves the recursions for the actual graph decomposition. [RunIndependentSample](Subthree/RunIndependentSample.lean) gives the signed jump representation and independence of the regular pair from every prefix array, allowing additional standard Borel observations.

## Nonnegative jumps on the graph sample in Sections 51 and 52

[RemovalJump](Subthree/RemovalJump.lean) identifies the mean of a score multiplied by a window count with the integral of its jump. [RemovalSign](Subthree/RemovalSign.lean) tests the negative sets of the finite signed approximations and passes to the limit.

[SignalScaled](Subthree/SignalScaled.lean) bounds the negative contribution to a match pairing, allowing a separate column mask for each position. [RunMatchRectangle](Subthree/RunMatchRectangle.lean) transfers this estimate to every rectangle. [ListWeightedLocal](Subthree/ListWeightedLocal.lean) passes the sign through the finite stages of a local count. [CountNegativeCut](Subthree/CountNegativeCut.lean) reads each required count on the graph sample.

[RunJumpNonnegative](Subthree/RunJumpNonnegative.lean) proves nonnegativity almost everywhere. [RunDeletionSample](Subthree/RunDeletionSample.lean) combines this with the regular comparison, independence and ordered removal. [RunDeletionConclusion](Subthree/RunDeletionConclusion.lean) deduces the asymptotic bound conditional on the graph tests in [RunPathTests](Subthree/RunPathTests.lean).

## Mean-square convergence of the amounts removed in Section 52

[LossNested](Subthree/LossNested.lean) controls the squared change in a masked score by the difference of energies. [LossEnergy](Subthree/LossEnergy.lean) applies this even with two different lists by adding their weights. [RunLossCauchy](Subthree/RunLossCauchy.lean) gives the resulting Cauchy estimate, with the graph limit taken first. [RunLossUniform](Subthree/RunLossUniform.lean) applies it to the high-response columns of the second list.

[LossSublists](Subthree/LossSublists.lean) transfers the sharp estimate from all matches to a pair of sublists. [LossFactor](Subthree/LossFactor.lean) allows signed weights. [LossDualMask](Subthree/LossDualMask.lean) uses a maximizing column at each position to handle any fixed earlier mask directly. [RunPositionRest](Subthree/RunPositionRest.lean) shows that deleting the columns removes the entire overlap in pairings with admissible fixed tests. These include the earlier masks, bounded functions of finite row codes, and their mean-square approximations on matches.

[LossComparison](Subthree/LossComparison.lean) bounds the absolute difference from a proposed local mark value by testing against the difference with its clipped value.

## From a two-position identity to control of the local loss

[RunLocalPosition](Subthree/RunLocalPosition.lean) puts bounded functions of the local mark in the class of permissible tests. [RunLossLocal](Subthree/RunLossLocal.lean) proves the absolute error estimate by testing with a clipped value and using the Cauchy estimate on nested deletion sets. The error bound is taken in the order of the graph limit, finite approximation, then deletion threshold.

[RunRegularPosition](Subthree/RunRegularPosition.lean) removes the regular part using orthogonality. [RunHitRows](Subthree/RunHitRows.lean) upgrades estimates on every sequence of sublists to uniform bounds. [RunRootLoss](Subthree/RunRootLoss.lean) reduces the local estimate to the two-position identity RootPairing. [WordPairActual](Subthree/WordPairActual.lean) and [WordPairPrediction](Subthree/WordPairPrediction.lean) give the two finite expansions used to compare matches outside the first group to their prediction.

## Rooted prediction and simultaneous deletion

[WordPairLimit](Subthree/WordPairLimit.lean) applies the two-slot estimate with injective label maps. [WordPairSublists](Subthree/WordPairSublists.lean) uses two tagged copies of each position to allow arbitrary first-slot sublists, and [PrefixOutsideLimit](Subthree/PrefixOutsideLimit.lean) identifies the second-slot count with matches outside the first group. [RunRootPairing](Subthree/RunRootPairing.lean) proves the rooted identity and hence the local absolute error estimate for the graph decomposition.

[LossSpectralList](Subthree/LossSpectralList.lean) approximates the large-response columns by a bounded family after a spectral truncation. A missed large response costs a squared approximation error. [LossCollisionCost](Subthree/LossCollisionCost.lean) combines that estimate with two Frobenius bounds. [RunCollision](Subthree/RunCollision.lean) shows that the maximum scaled intersection over separated pairs tends to zero in mean. [RunUnionRoots](Subthree/RunUnionRoots.lean) bounds the error in deleting the union instead of summing the losses, for every ordered tuple of distinct leaders at once.

## From graph losses to ordered statistics

[PrefixReader](Subthree/PrefixReader.lean) and [PrefixOrdinalMark](Subthree/PrefixOrdinalMark.lean) read graph losses and local predictors at each ordinal in a fixed prefix. [RunThresholdLimit](Subthree/RunThresholdLimit.lean) obtains convergence along a sequence of thresholds to the actual jump at every active position almost surely. [RunWeightedGap](Subthree/RunWeightedGap.lean) controls differences between thresholds after multiplication by any fixed power of the count. [RunJumpGap](Subthree/RunJumpGap.lean) passes that estimate to the limiting jumps by Fatou's lemma.

[RunOrderedReading](Subthree/RunOrderedReading.lean) compares the capped reward, mass and scaled linear correction over the same ordered selections. [RunTotalEnvelope](Subthree/RunTotalEnvelope.lean) gives a common integrable error of arbitrarily small mean for every sufficiently late threshold. [PathMarkedEvent](Subthree/PathMarkedEvent.lean) and [RunTotalsMeas](Subthree/RunTotalsMeas.lean) give measurability for arbitrary measurable sets of tuple marks.

## Ordered graph averages

[RunBulkLimit](Subthree/RunBulkLimit.lean) and [RunTotalsBound](Subthree/RunTotalsBound.lean) control all three readings by a common integrable function at fixed threshold. [RunTotalsPassage](Subthree/RunTotalsPassage.lean) reduces the limiting integrals to these fixed thresholds. [PathSimultaneousSections](Subthree/PathSimultaneousSections.lean) gives a single sequence of finite tests with eventual agreement across every active tuple almost surely, and [RunReportSections](Subthree/RunReportSections.lean) transfers the three integrals by dominated convergence.

[RunSplitLimit](Subthree/RunSplitLimit.lean) proves convergence using separate losses at the original positions. [RunUnionLimit](Subthree/RunUnionLimit.lean) identifies this limit with the score obtained by actually deleting the union. [RunUnionAverage](Subthree/RunUnionAverage.lean) passes to the averages on every internal event. [RunOrderedApproximation](Subthree/RunOrderedApproximation.lean) concludes approximation by finite batches subject to their realization at each fixed stage.

## Finite batches and the final bound

[PrefixStageAgreement](Subthree/PrefixStageAgreement.lean) proves that the finite stage selects exactly the correct tuples outside a rare event. [PrefixTupleTest](Subthree/PrefixTupleTest.lean) uses one bit of activity and one finite code per position on each row. [PrefixTupleCount](Subthree/PrefixTupleCount.lean) bounds the number of candidates and code pairs by the graph parameter to the power \(3k+1\) for every fixed tuple length \(k\) and all sufficiently large graph indices along the ultrafilter. [RunStageBatch](Subthree/RunStageBatch.lean) includes the type label, retains the graph colour, and uses one common deletion for each ordered candidate.

[RunGraphApproximation](Subthree/RunGraphApproximation.lean) proves simultaneous approximation of the three graph integrals. [PathRestrictedSigned](Subthree/PathRestrictedSigned.lean) passes signed integrable tests to the counting measure. [PathInsertIntegrable](Subthree/PathInsertIntegrable.lean) uses removal to prove integrability and centring of the reduced score. [RunPredictionAmounts](Subthree/RunPredictionAmounts.lean) and [RunPredictionCenter](Subthree/RunPredictionCenter.lean) identify all three integrals after disintegration on the original type event.

[RunOrderedTests](Subthree/RunOrderedTests.lean) proves the required ordered deletion tests. [RunDeletionProof](Subthree/RunDeletionProof.lean) supplies them for every run with the graph decomposition. [RamseyBound](Subthree/RamseyBound.lean) concludes the strict bound and gives its equivalent integer comparison.

## From integrals to finite sums

[SamplingContour](Subthree/SamplingContour.lean) passes to the limit in the rectangle formula. [SamplingFourier](Subthree/SamplingFourier.lean) shifts each Fourier coefficient towards its decaying side. [Trapezoid](Subthree/Trapezoid.lean) uses Poisson summation and the sum of the two geometric bounds. [SampleCumulant](Subthree/SampleCumulant.lean) and [SegmentData](Subthree/SegmentData.lean) prove that each amplitude is nonincreasing in absolute frequency. [GridTail](Subthree/GridTail.lean) controls the omitted frequencies by the last retained amplitude.

The two-variable mesh has step 0.092 and ends at index 359. The one-variable mesh has step 0.145 and ends at index 1599. Both use the same samples and intermediate targets as the paper. The sampling error proof uses a common contour shift of 0.43. [BoundaryMass](Subthree/BoundaryMass.lean) bounds the shifted rational weight at frequency \(x\) by four times the real weight at \(2x\). [GridError](Subthree/GridError.lean) proves the lower bound with this correction. [GridChecks](Subthree/GridChecks.lean) and [RowSlack](Subthree/RowSlack.lean) verify in Lean that all 69 intermediate targets would suffice, allowing for the correction and the offset in the single-variable case.

## From continuous parameters to corners

[DividedKernel](Subthree/DividedKernel.lean) uses products of resolvents to give the divided differences of the cumulant, including coincident scales. [MidpointBound](Subthree/MidpointBound.lean) moves each scale to the midpoint and controls the error with the next order. [RefinedBounds](Subthree/RefinedBounds.lean) uses the normalization of divided differences, so `B2` is half the second derivative bound in the paper. [ScaleHeight](Subthree/ScaleHeight.lean) keeps the decay of the modulus along the frequency line.

[ExpInterpolation](Subthree/ExpInterpolation.lean) bounds the error of a complex exponential by cancellation of the linear terms. [CornerError](Subthree/CornerError.lean) gives the two-variable interpolation error, capped at twice the modulus. [CornerSum](Subthree/CornerSum.lean) pairs the two sides and bounds both the interpolation loss and the final tail. [SegmentCells](Subthree/SegmentCells.lean) covers the initial segments, and [CellTree](Subthree/CellTree.lean) proves that a finite sequence of splits covers them down to the leaves. These theorems allow arbitrary split positions and include zero-width intervals.

## Shorter grids and integer arithmetic

[EarlyStop](Subthree/EarlyStop.lean) proves that including one more frequency never lowers the sum after the tail correction. [EndpointHeight](Subthree/EndpointHeight.lean) proves a second modulus estimate. When \((\Re z)^2\leq 3(\Im z)^2\), the real cumulant on any scale interval is bounded by its endpoint values. The derivative of the difference from a fixed level, multiplied first by the squared scale, has the sign of a quadratic. The mean value theorem rules out an interior peak. [CornerModulus](Subthree/CornerModulus.lean) uses the four vertex moduli in this case and the zero-frequency vertices in the remaining case.

[ScaledCorner](Subthree/ScaledCorner.lean) includes the rotation in the first table and the weights in the second. [TableProof](Subthree/TableProof.lean) combines rounding, interpolation and the tail estimate. [PackedProduct](Subthree/PackedProduct.lean) recovers a dot product with at most 1,600 nonnegative 48-bit entries as the middle base-\(2^{128}\) digit of a product of integers. [PackedSigned](Subthree/PackedSigned.lean) subtracts a constant bias when decoding signed entries. [BlockCheck](Subthree/BlockCheck.lean) proves the integer comparison sufficient for every pair of accurately decoded tables. The proof requires a separate justification of [accuracy](Subthree/ScaledCorner.lean) for each table used.

## Certified complex function values

[SeriesGroups](Subthree/SeriesGroups.lean) represents the first 32 terms of an exponential series by four integer polynomials. [SeriesRadial](Subthree/SeriesRadial.lean) scales the real exponent, [SeriesPeriods](Subthree/SeriesPeriods.lean) bounds the cost of reducing the angle and [SeriesExp](Subthree/SeriesExp.lean) gives the complex error. The fixed-point denominator is \(10^{27}\).

[LogResidual](Subthree/LogResidual.lean) verifies a proposed complex logarithm by exponentiating it and bounding the residual. [LogTicket](Subthree/LogTicket.lean) and [CumulantCheck](Subthree/CumulantCheck.lean) account for the division by the squared scale and final rounding. Whenever the check succeeds, the computed cumulant differs from the exact one by at most \(2.5\times10^{-12}\). The nonzero-scale checker requires a scale between 0.001 and 1. There is a separate zero-scale check.

[SampleTables](Subthree/SampleTables.lean) and [LogTables](Subthree/LogTables.lean) certify 676,600 cumulant values on 2,334 grids, counting frequency zero. These include 400 extra entries at scale 0.5 on the single grid with parameter 0.66. The zero-scale value uses the Gaussian formula. Every candidate in the other tables has a proof by integer evaluation in the kernel.

[GridVertices](Subthree/GridVertices.lean) gives the error of the rotated exponential at all admissible pairs of masses. [GridSample](Subthree/GridSample.lean) carries the weight and the rounding to the dot product precision. [TileRound](Subthree/TileRound.lean) and [TileEntry](Subthree/TileEntry.lean) prove the error allowance for all four corners at one frequency. [EntryPack](Subthree/EntryPack.lean) packs all frequencies up to the selected cutoff and proves that the resulting digits recover the entries.

[IntegerRoot](Subthree/IntegerRoot.lean) bounds square roots in both directions. [PatchCap](Subthree/PatchCap.lean) uses the four rounded vertex magnitudes at the reference frequency to compute a common upper bound on the whole rectangle. The verified rows use this enclosure.

## All 69 independent expectation bounds

[FullRows](Subthree/FullRows.lean) proves `checked_fourier` without hypotheses by traversing the original lists of paired and single rows in order. [CheckedTree](Subthree/CheckedTree.lean) proves that successful subdivision checks cover the full ranges, including the endpoints. The 69 [route files](Subthree/Routes) contain 201,054 leaves. The inputs include 27,679 [columns](Subthree/Columns), 2,249 [interval tables](Subthree/Slices) and 36,435 [sides](Subthree/Sides). The full proof uses exact integer arithmetic in the kernel.

### A worked row

[Row038](Subthree/Routes/Row038.lean) is the 32nd entry of [minima.txt](Paper/minima.txt). The file index starts at zero and includes the seven single rows first. This entry has band 2, parameters 0.12 and 0, and offset parameter \(-0.62\). The integer target for the discrete sum is \(45708342923245/2^{46}\).

[DerivativePoly](Subthree/DerivativePoly.lean) clears the complex denominators. [DerivativeNorm](Subthree/DerivativeNorm.lean) bounds the effect of the midpoint cumulant error. [SliceDerivatives](Subthree/SliceDerivatives.lean) and [SliceContrast](Subthree/SliceContrast.lean) extend the bounds to the entire scale interval. [FactorCodes](Subthree/FactorCodes.lean) gives the rounded interpolation factor for both directions of the mass segment.

[Columns](Subthree/Columns/Part001.lean) and [Slices](Subthree/Slices/Part001.lean) supply integer data. Each entry has a proof checked by the kernel. [PackPrefix](Subthree/PackPrefix.lean) proves that shorter cutoffs can reuse these data. [Sides](Subthree/Sides/Part001.lean) certifies 196 different sides. The four trees have 398 leaves in total. Every split and all sixteen comparisons at every leaf are checked. [RowCertificate](Subthree/RowCertificate.lean) combines these bounds with the contour, sign and spectral arguments to prove the original independent-law inequality with no additional hypotheses.

## Scalar checks and optimization

[Catalogue](Subthree/Catalogue.lean) projects the witness list onto exactly the 196 blocks of the previously checked descent table. The kernel verifies the integer arithmetic in [Joint](Subthree/Joint/Cases072.lean) and [Outer](Subthree/Joint/Outer004.lean) and their companion files. The 903 two-column intervals each use two orientations in six variance bands, giving 10,836 comparisons. The 324 one-column certificates use a tangent or a one-variable Fourier row. [Exhibit](Subthree/Exhibit.lean) and [FeeBridge](Subthree/FeeBridge.lean) turn the tests into record coverage. The interval interpolation, exponential and logarithmic enclosures, mixture constraints and branch budgets are proved in Lean.

[Charge](Subthree/Charge.lean) defines the regular cost as a supremum over finite profiles with a Gaussian selector. [Selector](Subthree/Selector.lean) proves thinning and a Bessel bound. [FeeSeries](Subthree/FeeSeries.lean) supplies the nonnegative power series. [RateAudit](Subthree/RateAudit.lean) checks how 23,478 two-column requests use 5,525 entries in 494 rows. The one-column parameters are kept exactly. [RankPrice](Subthree/RankPrice.lean) covers all positive ranks via the gamma tangent formula and the normal comparison polynomial, using the gamma and normal quantiles defined in this project.

[MomentBox](Subthree/MomentBox.lean) proves attainment on the compact closure of the moment vectors. [DualMoment](Subthree/DualMoment.lean) proves optimality of the corresponding dual coefficients. A signed density with one negative interval and positive tail gives a Laplace transform with at most two negative zeros. [TwoRoots](Subthree/TwoRoots.lean) proves strict negativity of its derivative at the first of two zeros. The Hessian rules out a repeated smaller coefficient. [AngleIdentity](Subthree/AngleIdentity.lean) proves the tilted beta identity by integration on the angle interval. [NoOutlier](Subthree/NoOutlier.lean) uses a direct slope argument and the direction `(y,-x)` in the restricted Hessian to rule out a single smaller coefficient. [Stationarity](Subthree/Stationarity.lean) combines these arguments to prove equality under the critical point conditions.

## Gaussian identities and the linear coordinate

[GaussianFrame](Subthree/GaussianFrame.lean) derives the joint law and independence of the Gaussian coordinates from the Laplace integral in a frame. [RadiusLaw](Subthree/RadiusLaw.lean) identifies the distribution of half the squared radius in every nonempty coordinate subset. The proof uses [uniqueness at integer arguments](Subthree/LaplaceUnique.lean) by polynomial approximation on the unit interval. [GammaPartial](Subthree/GammaPartial.lean) integrates the positive part of the quantile minus the radius. Together these prove `gamma_radial` without further assumptions on the frame. [FrameMoments](Subthree/FrameMoments.lean) proves the score second moment directly from the frame law.

[QuantileCompare](Subthree/QuantileCompare.lean) compares the normalized gamma flux with the normal density evaluated at its quantile. At an interior extreme of their difference the slopes agree. The differential equations bound the absolute error by the scale times the maximum of the absolute product of the normal quantile and density. [QuantileLimit](Subthree/QuantileLimit.lean) uses secants and concavity to deduce convergence of standardized quantiles. [MeanCoupling](Subthree/MeanCoupling.lean) proves convergence in mean absolute error from the second moments.

[SelectorRule](Subthree/SelectorRule.lean) conditions a selector on its Gaussian coordinates. [CoupledBlocks](Subthree/CoupledBlocks.lean) replaces the normal coordinate by a function of the new radius with exactly the same joint law. [BlockSelector](Subthree/BlockSelector.lean) uses exchangeability and independence to identify the new moments. [BlockProfile](Subthree/BlockProfile.lean) preserves the old coordinates and computes the total squared contribution of the added block. [ReplaceLinear](Subthree/ReplaceLinear.lean) proves `Append.replacement` and reduces the ball inequality to `Box.Necessary` alone.

## Equality of the positive weights

[LevelLaw](Subthree/LevelLaw.lean) defines the probability measure on a positive level of the weighted sum of squared coordinates. Start with the proportions of independent squared standard normals. Multiply each proportion by the level divided by its weight, then reweight by the exponential of minus half the sum of these new coordinates and normalize.

[GaussianScale](Subthree/GaussianScale.lean) and [RadialIndependence](Subthree/RadialIndependence.lean) prove that the direction is independent of the radius. [FractionLaw](Subthree/FractionLaw.lean) identifies the split within a group by polynomial moments. [LevelSplit](Subthree/LevelSplit.lean) and [SplitWeight](Subthree/SplitWeight.lean) separate this split from the other variables under the exponential weight. [LevelRotation](Subthree/LevelRotation.lean) proves the two rotation identities for the mixed moments.

Take one coordinate of smaller weight and the whole group sharing a larger weight. [SurfaceBlock](Subthree/SurfaceBlock.lean) computes the second moment of their combined contribution. [MatrixGroup](Subthree/MatrixGroup.lean) bounds it using the quadratic form on the first coordinate and the average of the others. [TiltTangent](Subthree/TiltTangent.lean) and [TiltMixture](Subthree/TiltMixture.lean) apply a supporting line to the angular inequality. This rules out every unequal pair in [SurfaceEqual](Subthree/SurfaceEqual.lean). [LevelEqual](Subthree/LevelEqual.lean) supplies the angular identity and deduces equality under the two moment conditions. This argument avoids needing a separate theorem on the shape of the convolution density.

## Stationarity at a dual maximum

[EllipsoidLaw](Subthree/EllipsoidLaw.lean) rescales each Gaussian coordinate by the square root of its positive coefficient. Half the squared length in these coordinates is the radial variable. [EllipsoidCut](Subthree/EllipsoidCut.lean) proves existence of a positive cutoff at each interior selection probability. [EllipsoidShell](Subthree/EllipsoidShell.lean) identifies the normalized boundary density with the law in [LevelLaw](Subthree/LevelLaw.lean).

[StretchDensity](Subthree/StretchDensity.lean) varies the scale of one coordinate, holding the integration region fixed. [MovingEndpoint](Subthree/MovingEndpoint.lean) computes the effect of that same variation by moving the endpoint of each radial integral. Equating derivatives in [BoundaryDeficit](Subthree/BoundaryDeficit.lean) gives the integration by parts identity for each selected second moment.

[ActiveProfile](Subthree/ActiveProfile.lean) extends a selector back to the full dimension. [ActiveOptimum](Subthree/ActiveOptimum.lean) proves that the lower cutoff wins against the closure of the feasible set. [ShellMaximum](Subthree/ShellMaximum.lean) reoptimizes the dual coefficients. [ShellBalance](Subthree/ShellBalance.lean) deduces equality of the coordinate means and the value of the normalizing constant.

For curvature, [ShellStrip](Subthree/ShellStrip.lean) moves the radial cutoff by a small multiple of a centred angular function. It weights the changed strip by the density at the original cutoff divided by the current radial density, times a fixed number strictly between zero and one. This keeps the selector in the unit interval. [StripIntegral](Subthree/StripIntegral.lean) integrates the strip exactly. [StripMass](Subthree/StripMass.lean) shows that the total probability stays fixed and the coordinate moments vary quadratically. [DualCurve](Subthree/DualCurve.lean) and [ShellPath](Subthree/ShellPath.lean) apply the second derivative test. [ShellVariance](Subthree/ShellVariance.lean) takes the fixed multiplier to one. [ShellCurvature](Subthree/ShellCurvature.lean) obtains the required matrix inequality. This proves both inputs of `Level.equal` and hence [the Gaussian ball bound](Subthree/BallBridge.lean) without assuming a shape theorem for a convolution.

## Checking all regular prices

The 5,525 two-column prices and 324 one-column requests give 5,849 tests at each rank or interval. Each integer certificate is shared across all requests at the same probability in its row. [RowCoverage](Subthree/RowCoverage.lean) proves coverage. [PriceInequality](Subthree/PriceInequality.lean) proves that a one-sided polynomial estimate certifies the logarithmic cost.

* [SmallBridge](Subthree/SmallBridge.lean) covers ranks 1 through 127, giving 742,823 comparisons. [GammaSweep](Subthree/GammaSweep.lean) brackets the ratio of the gamma distribution function to its flux. [FluxBounds](Subthree/FluxBounds.lean) bounds the flux using the gamma recurrence, bounds on pi and an exponential series. [TangentTest](Subthree/TangentTest.lean) uses a rational tangent point, which need only be positive.
* [TailBridge](Subthree/TailBridge.lean) covers ranks from 128 onward in 128 closed intervals of the scale, giving 748,672 comparisons. [NormalSquare](Subthree/NormalSquare.lean) identifies the law of half a squared standard normal. [NormalBracket](Subthree/NormalBracket.lean) and [NormalHeight](Subthree/NormalHeight.lean) use the gamma estimates to enclose the absolute quantile and bound the normal density. [MeshBound](Subthree/MeshBound.lean) proves the polynomial upper bound with endpoint choices and rounding.
* [ScalarBridge](Subthree/ScalarBridge.lean) combines both checks with the Gaussian ball theorem to prove `regular_fees`. Its type has no numerical hypotheses.

## From independent expectations to finite parameter families

[ComplexSpectrum](Subthree/ComplexSpectrum.lean) proves the complex moment formula by analytic continuation. [CumulantKernel](Subthree/CumulantKernel.lean) integrates a rational function of the complex variable to include the scale zero continuously. [CumulantLog](Subthree/CumulantLog.lean) evaluates the integral via the principal logarithm away from zero. [AnalyticCumulant](Subthree/AnalyticCumulant.lean) controls the infinite series locally on the strip.

[CauchyInverse](Subthree/CauchyInverse.lean) proves Fourier inversion for the exponential of minus half the absolute difference of the exponents. [MinimumExpectation](Subthree/MinimumExpectation.lean) integrates this formula against the two laws and uses independence. This proves the exact expectation identity for the [Fourier objective](Subthree/FourierIntegral.lean). The identity is unconditional for all spectra satisfying the scale caps.

For the extremal argument, multiply the frequency integrand by a Gaussian damping factor. [FourierLimit](Subthree/FourierLimit.lean) proves convergence as the damping vanishes. [FourierInsert](Subthree/FourierInsert.lean) bounds a cumulant inserted into the integrand. [RightIntegral](Subthree/RightIntegral.lean) and [FourierVariation](Subthree/FourierVariation.lean) prove the one-sided derivative along a move towards a point mass.

[MinimumShape](Subthree/MinimumShape.lean) proves all the required first variation conditions from the sign order of the third derivative of the smoothed minimum under translation. [ShiftNonzero](Subthree/ShiftNonzero.lean) excludes flat intervals by analyticity and Fourier inversion. [ShiftExchange](Subthree/ShiftExchange.lean) expresses the variation as an exponential average. [ShiftSigns](Subthree/ShiftSigns.lean) and [LaplaceOrder](Subthree/LaplaceOrder.lean) use integration and exponential tilts to control sign changes, ties and the number of zeros.

[GammaAtom](Subthree/GammaAtom.lean) factors each tilted array term with the scale cap two, treating the zero scale separately. [GammaKernel](Subthree/GammaKernel.lean) identifies the third derivative up to a positive factor and an increasing affine change of variable. [GammaBridge](Subthree/GammaBridge.lean) applies this to the three orientations needed for the rows. [RestorePole](Subthree/RestorePole.lean) proves that multiplying by any finite number of exponential transforms of either sign preserves the desired order. [OrderInverse](Subthree/OrderInverse.lean) proves closure under dominated limits.

**Proof of the sign order.** [HeatExpansion](Subthree/HeatExpansion.lean) handles a constant, a term linear in frequency, and the transform of a density on the two half-lines. [HeatStep](Subthree/HeatStep.lean) and [HeatOrder](Subthree/HeatOrder.lean) compare equal steps after division by the Gaussian. [StepOrder](Subthree/StepOrder.lean) applies this comparison at a rightmost maximum. [CubicPole](Subthree/CubicPole.lean) and [HalfTails](Subthree/HalfTails.lean) supply the partial fractions and density inequalities. [PoleMixture](Subthree/PoleMixture.lean) covers convex combinations and [MixtureLimit](Subthree/MixtureLimit.lean) includes the two endpoints by continuity.

[Interlace](Subthree/Interlace.lean) concatenates adjacent scale intervals by a convex combination identity. [LogMesh](Subthree/LogMesh.lean) and [MeshLimit](Subthree/MeshLimit.lean) approximate fractional powers by products over disjoint subintervals. For \(n\) subintervals between \(a\) and \(b\), the logarithm error is at most \(u^2(b-a)^2/n\) at frequency \(u\). [PositiveShapes](Subthree/PositiveShapes.lean) sorts the scales and separates integer powers. [GammaOrder](Subthree/GammaOrder.lean) puts together the two orientations. This proves [Signs](Subthree/ReducedRows.lean) for every array in the optimization argument.

[FiniteExtreme](Subthree/FiniteExtreme.lean) minimizes over a fixed number of coordinates on each side. Each side may have any length of at least four. Moving toward occupied scales shows that the first variation is equal at all of them. By [VariationShape](Subthree/VariationShape.lean), under the zero-count condition there cannot be four distinct occupied scales. A repeated or empty entry gives a free slot. Moving towards a new scale in that slot proves global minimality of the occupied scales in [VarianceMinimum](Subthree/VarianceMinimum.lean). The sign conditions imply uniqueness of a positive minimizing scale. If zero also occurs, the minimum value is positive. Reducing total mass would then help unless the lower variance endpoint is active. [VarianceCases](Subthree/VarianceCases.lean) obtains exactly the required two segments.

[SpectrumArray](Subthree/SpectrumArray.lean) moves the omitted tail variance to the Gaussian component when truncating. [SmoothLimit](Subthree/SmoothLimit.lean) extracts a convergent subsequence on the compact parameter segments. [SpectralExtreme](Subthree/SpectralExtreme.lean) transfers the strict lower bound and [ReducedRows](Subthree/ReducedRows.lean) specializes the result to all rows. This argument avoids a compactness theorem for general spaces of infinitely divisible laws.

## How the checked arguments fit together

**From graphs to simultaneous tests.** Sections 1–2 and 58 use the score, mixed pivot histories, initialization, finite induction and diagonal comparison in the Subthree library. The rounded profile has 395 knots, 324 one-column choices and 903 degree intervals. There are 4,260 descent inequalities. [Table](Subthree/Table.lean), [Continuum](Subthree/Continuum.lean) and [Listed](Subthree/Listed.lean) verify the cover and its use for real parameters. The graph estimates in Section 4 include the shift derivatives, retained mass, support, operator and entropy bounds. Section 34 has the weighted exponential test and finite error estimate in [Pivot](Subthree/Pivot.lean). The transfer in [Reduction](Reduction.lean) assumes the finite approximation and splitting hypotheses. [Fibres](Subthree/Fibres.lean) selects a single type on which the ordinary tests, all tuple orders and all finite windows hold simultaneously.

**From the tests to an upper bound.** [Points](Subthree/Points.lean) counts distinct positions with multiplicities for coincident marks. [Generating](Subthree/Generating.lean) sums the ordered inequalities with factorial coefficients and keeps a difference of products inside the positive expansion. [Unmarked](Subthree/Unmarked.lean) recovers the unweighted moments from the attached measures. [Common](Subthree/Common.lean) cancels the window density while retaining a penalty for both compensation errors. The original colour selects both branches. [Outside](Subthree/Outside.lean) removes the penalty by Fatou's lemma.

[Direct](Subthree/Direct.lean) treats large mass. [Accounts](Subthree/Accounts.lean) handles the interpolation and the extra cost on the other region. [PowerRatio](Subthree/PowerRatio.lean) compares the exponential remainders by a covariance inequality for series. [Slopes](Subthree/Slopes.lean) uses supporting lines of the exponential. [Integrate](Subthree/Integrate.lean) integrates the segment of possible exponents. [DoubleBound](Subthree/DoubleBound.lean) and [SingleBound](Subthree/SingleBound.lean) close the two budget comparisons. Association is applied after taking the window limit.

**From one-variable tests to a lower bound.** [Variance](Subthree/Variance.lean) derives square integrability and a second moment bound from centred exponential tests tending to zero. [SingleTests](Subthree/SingleTests.lean) specializes this to rational parameters and proves almost sure vanishing at zero weight. [Scales](Subthree/Scales.lean) uses finite rational moments to rule out scales above one under the spectral hypothesis. [Bands](Subthree/Bands.lean) verifies the six intervals and their scale caps. [ChooseRecord](Subthree/ChooseRecord.lean) places the smaller variance second, including ties, and uses the row in the correct colour order. The tangent option in [OneRecord](Subthree/OneRecord.lean) needs only the first moment and the vanishing second coordinate.

## Verification

With Elan, the pinned Lean and mathlib 4.35.0, a POSIX shell and Python 3.10 or later, run the following command in this directory.

~~~sh
sh verify.sh
~~~

The script checks both Fourier row transcriptions, fetches the imported mathlib cache, compiles the project in dependency order, audits declarations and runs kernel replay. The first build needs network access, several GB of disk space and time for the numerical proofs. The archive contains about one GB of uncompressed sources. Both compilation and kernel replay can take hours. To check the extracted files before rebuilding, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

[verification.txt](verification.txt) records compilation and kernel replay of the 4,761 local modules. The 1,577-module numerical checkpoint had a full replay. Each subsequent increment replayed its additions and the updated public import and checked the inherited files against the previous version. [axioms.txt](axioms.txt) covers 130,880 explicitly named public lemmas and theorems. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The two final threshold statements have no premises. The implication lemmas in this guide are intermediate results.

[Witnesses/check.py](Witnesses/check.py) regenerates the 31 data modules in a temporary directory. Run `python3 -B Witnesses/check.py` for this optional provenance check. Platform differences in elementary functions may change a rounded candidate. The integer literals in the Lean sources are the inputs to the formal checks. The [manuscript and numerical programs](Paper/README.md) are an earlier snapshot. References there to open assumptions predate the completed Lean proof.


[ScalarWitnesses/check.py](ScalarWitnesses/check.py) regenerates the 60 additional data files used by the regular price proof. The optional command `python3 -B ScalarWitnesses/check.py` needs Python 3.11 or newer, NumPy and SciPy. Regeneration was checked with Python 3.14.4, NumPy 2.5.2 and SciPy 1.18.0. Different inverse quantile approximations may give different candidate integers. Lean checks the stored integers directly with `decide +kernel` and does not call either numerical library.

## Supplement

[Further results](Checks/Further.md) include a tighter decimal bound from the same rate and a restriction on the local price tests. The separate kernel check is recorded in [Checks/further.txt](Checks/further.txt).
