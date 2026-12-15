# Manuscript and numerical certificate

The article is a proposed proof of the sub-three bound. The formal project, including its list of open assumptions, is one directory above this one. The checks below distinguish the exact cover geometry from the numerical comparisons that justify the proposed prices.

## Typesetting

Run `python3 -B build.py` with Tectonic, ReportLab and pypdf available. The output is a standalone `ramsey-proof.pdf`. The build checks the references, section numbers, bookmarks, links and absence of attachments. A plain Tectonic run on `ramsey-proof.tex` typesets the body without the navigation added by this script. The supplied PDF was built with pypdf 6.10.2 and ReportLab 5.0.0.

## Numerical certificate


In this directory with Python 3, python-flint, NumPy and a C++17 compiler available as c++, run

    python3 -B check.py

This recomputes the bounds for the continuous parameters and all integer ranks and checks the profile and tilt tests using the stored witnesses. It uses about 1.6 GB of scratch space for the Fourier vectors and four workers. The run recorded in check-results.txt used Python 3.14.4, python-flint 0.9.0 and NumPy 2.5.2.

* normal.py verifies the upper bounds in normal.txt. It tests ranks 1 through 127 by incomplete gamma integrals and bounds the infinite tail by 128 intervals using Section 55. Its Newton steps choose trial thresholds. Each upper bound holds at every positive trial threshold.
* gamma.py and product.cpp check the lower bounds in minima.txt and single.txt by recomputing all 62 two-variable and 7 one-variable minima. The program checks the error bounds at all four corners of each interpolation cell.
* cover.py checks the witnesses in cover.txt, the price inequalities and the profile at all the endpoints, and the 324 one-column regular costs using check_scalar from normal.py. Run python3 -B cover.py for just this stage using the supplied tables.
* diagnostics.py gives a second implementation of the cost and Fourier calculations. Run python3 -B diagnostics.py with NumPy and assertions enabled. It evaluates the gamma distribution function with 200 terms of its positive series, reconstructs the cells and their Fourier bounds, multiplies rounded matrices and checks each minimizing pair in integer arithmetic. It uses ordinary floating point. Differences in rounding across platforms are possible.
* crosscheck.py repeats the profile and price comparisons at 48 decimal digits, using only the standard library. It takes the regular costs and Fourier bounds as inputs. It uses ordinary rounding for comparison. Run python3 -B crosscheck.py with Python 3.10 or later and assertions enabled. The logged locations refer to the one-based line of cover.txt, followed where applicable by the knot index or a zero-based branch index.

## From the numerical parameters to the rational cover

Run `python3 -B rounding.py` in this directory. It reads the rounded declarations in the adjacent Subthree directory and the original inputs in cover.txt. Compare with [rounding-results.txt](rounding-results.txt). The optional `python3 -B generate.py` regenerates the table sources in Subthree/Table and Subthree/Table.lean. It writes those files, so use a fresh copy when comparing them. Verification does not require regeneration.

The Lean table uses integers in units of \(10^{-12}\). Each plan is normalized to red weight one. Its root score has effective weights \(1/w\) and \(u/w\), and its prices in those units are \(A/w\) and \(C/w\). The support loss is also in root units.

* For two active columns, write \(S=10^{12}\). The generator uses \(W=\lceil S/\mu_1\rceil\) and \(U=\lfloor W\mu_2\rfloor\), so \(w=W/S\), \(u=U/S\) and each effective weight is at most its original value. This can only lower the nonnegative fees. The threshold at each endpoint is moved inward by \(10^{-10}\) from the rounded degree, staying above the density floor in the numerical test. The separate interval check proves \(A> -\log p-w\log D_1^+\) and \(C>-u\log q-w\log D_2^+\) at both endpoints. Convexity of the negative logarithm extends the comparison between endpoints.
* For one active column, the blue feature is identically one and its support and norm costs vanish. Its optimized factor is constant across histories. The generator rounds the red threshold down from its rounded degree and rounds the score weight up. The checker recomputes the actual inequalities for those values. For the common tangent it keeps the original locations and slope. The supporting line works independently of the adjusted threshold and weight. For the Fourier alternative it checks the variance condition again.
* The generated prices include a positive allowance of approximately \(2\cdot10^{-8}\). The interval check measures the surviving margin. The Lean proof checks the integer prices themselves, the supports at the knots, both descent budgets, the slope tests and coverage after interpolation. The interval computations and distributional arguments justifying the price comparison are external to the kernel proof.

## The transfer theorem

See [Reduction.lean](../Reduction.lean). The objects below are inputs or conclusions of the conditional transfer. The matrix inequalities at a score maximum are proved separately in the Subthree modules.

### Assumptions of the transfer

| Input | Mathematical role | Where the paper argues for it |
| --- | --- | --- |
| Frame, Column, Mode, Quote | A weighted finite row space with a fixed edge colour, two overlap matrices, regular terms and the bounds for the four kinds of test | Sections 4, 26–33 and 40 |
| CoreLink.moments and Approx | For every pair of coding events and every integer cap, batches of rectangles approximate the three moments in (53.2). The normalized price errors and the total additive error tend to zero. | Sections 32 and 46–53 |
| Split.original and Split.selected | Conditional on the number of points in a window, the marks are independent samples. Choosing ordered indices leaves the indicated residual score law. The hypotheses are the two count expansions before factorial cancellation. | Sections 48–51 |
| Attached, WindowLink, Model.Lists | The tuple counts are over the original outcome. Normalized mark laws have the required product measure after scaling. Larger windows add tuples with multiplicities. | Sections 47–53 |
| Factors, pairing and good | Finite Gram pairings converge to the mean conditional covariance. Any additional almost sure properties to be retained must already hold. | Sections 49–53 |

The construction of those inputs is still a written mathematical argument. In particular the transfer assumes the graph price estimates, the existence and convergence of the common limit, the uncoloured count expansions and the relevant measurability and integrability. The Gaussian and quadratic representations, their dependence properties, the verification of the loss at a match and the final numerical comparison are outside the Lean theorem.

### Conclusions of the transfer

* Box.from_deletion turns the conditional price input of Section 33 into an unnormalized rectangle bound, paying explicitly for tiny rectangles and the diagonal. Batch.add_bounds and Approx.bound sum the estimates and take limits.
* Split.insert and Split.projection derive the uncoloured removal identity (51.3) and the tuple intensity by cancelling the Poisson factorials. No colour independence is used.
* Codes.dominate, Link.domination and Trial.price_all pass from countably many coding sets to arbitrary nonnegative measurable mark tests. Priced.common returns to the original sample. The single colour function in Model cannot change with the tuple or the price test.
* PriceOn.ordered_bound and PriceOn.exhaust give the product on the right of (3.6) and the increasing-window limit. Model.Ordered uses nonnegative real test functions with finite tilted integrals. The nullary product is included.
* Inputs.on_one_type establishes all tests simultaneously almost surely. Factors.sign and select_type then give one fibre of nonnegative covariance. Ramsey.graph_to_law returns that fibre, one probability law, the specified almost sure properties, (3.6)–(3.8) and the joint moment bound. The logarithmic estimate (3.8) is given in exponential form. The costs J and K are parameters.
