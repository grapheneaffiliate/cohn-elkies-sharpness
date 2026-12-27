# Theorem ledger

This ledger concerns the Lean statements in the accompanying source tree.
The [paper](paper/classification.tex) is a guide to the proof. The detailed
[verification ledger](audit/RUNS.md) specifies the acceptance checks.
Unless qualified, declarations below are in `Sharpness.Packing`.

## A. Unconditional results

The dimension is an integer $d\geq 3$ and $r>0$ is the minimum allowed
distance between distinct centers. The Fourier transform uses the kernel
$\exp(-2\pi i x\cdot \xi)$. All balls in the density definition are open.

* For $S\subseteq\mathbb R^d$, write $\bar\rho(S)$ for the upper limit,
  as real $R$ tends to infinity, of the center count in the ball of radius
  $R$ at zero divided by its volume. Let $D_d(r)$ be its supremum over
  **all** $r$-separated sets.
* Write $B_d(r)$ for the infimum of $f(0)/\widehat f(0)$ over real
  radial Schwartz functions with real nonnegative Fourier transform,
  $\widehat f(0)>0$ and $f(x)\leq0$ when $|x|\geq r$. Let
  $\mathcal C_r$ be the real continuous integrable functions with the
  same spectral and exterior signs and positive $\widehat f(0)$.
  Radiality is not a condition on $\mathcal C_r$.
* The [elementary extrema](Lean/ExplicitClassification.lean) expand
  the definitions [of the packing](Lean/Sharpness/Packing.lean) and
  [of the test ratio](Lean/Sharpness/HalfMass.lean). The broader
  class is [`Extension.Test`](Lean/LpoTest.lean). The code uses
  complex-valued maps with pointwise zero imaginary part and records
  the reality of the transform. Upper densities are extended
  nonnegative reals. The LP value is a real number.

### Classification and witnesses

For every $d,r$ above,

$$
0<B_d(r)=\min_{f\in\mathcal C_r}\frac{f(0)}{\widehat f(0)},\qquad
D_d(r)\leq B_d(r),\qquad
D_d(r)=B_d(r)\quad\Longleftrightarrow\quad d\in\{8,24\}.
$$

The minimum statement and the upper comparison hold in every positive
dimension. Any family containing the radial Schwartz tests and contained
in $\mathcal C_r$ has the same infimum. In each sharp dimension a
single radial Schwartz test at the given scale attains this infimum in
all these families. [`concrete_schwartz`](Lean/TestClasses.lean)
checks ratio $16$ at $(8,1)$ and ratio $1$ at $(24,2)$. No intermediate
family is empty when $r>0$.

In the classification range the following are equivalent.

1. The two optima agree.
2. An $r$-separated set $S$ and a test $f\in\mathcal C_r$ satisfy
   $\bar\rho(S)=f(0)/\widehat f(0)$.
3. A separated set has the sample property below after the prescribed
   change of scale.
4. The dimension is 8 or 24.

[`theorem_8_and_24`](Lean/SharpPair.lean) gives the minimum,
comparison and all three equivalences. The strength of the comparison
comes from optimizing over all admissible inputs on each side. No
minimizing sequence, analytic regularity, lattice hypothesis or
attainment assumption is supplied by the caller.

| Result | Declaration and proof location |
| --- | --- |
| General upper bound | [`cohn_elkies`](Lean/Sharpness/CEProof.lean) |
| Reverse implication from equality | [`Window.necessary`](Lean/ExpExclude.lean) |
| Sharp-direction examples | [`MagicBridge.sharp`](Lean/Proposed.lean), [`model_witnesses`](Lean/FullClassification.lean) |
| Strict gap in every other dimension | [`strict_gap_iff`](Lean/EightAndTwentyFour.lean) |
| Continuous minimum for $d>0$ | [`Extension.minimum`](Lean/LpoOptimal.lean) |
| Existence of a sharp continuous test | [`Extension.exact_test`](Lean/BroadClassification.lean) |
| Individual equality forces both optimizers | [`sharp_pair_iff`](Lean/SharpPair.lean) |
| Optimal radial Schwartz functions at both sharp dimensions and all scales | [`Extension.schwartz_minimum` and `Extension.common_witness`](Lean/TestClasses.lean) |
| Every intermediate test class | [`Extension.Intermediate.classification`](Lean/TestClasses.lean) |
| Periodic and nonperiodic witnesses for the very same test | [`two_packing_witnesses`](Lean/SharpPair.lean) |
| Positive value, both density conventions, deterministic translated limits | [`classification_complete`](Lean/Verified.lean) |
| Ball fractions and the imported `SpherePackingConstant` | [`Volume.native_classification`, `Volume.native_eight` and `Volume.native_twenty_four`](Lean/VolNative.lean) |

The packing fractions in the two sharp dimensions are $\pi^4/384$
and $\pi^{12}/12!$. For any $r>0$ the conversion factor from number
density to ball fraction is the volume of the ball of radius $r/2$.

### Proof of necessity

The short proof in [`ExpExclude.lean`](Lean/ExpExclude.lean) uses
an alternative proved from equality, followed by the exclusion of the
analytic branch. For tracing dependencies the following are important.

| Link | Where to inspect |
| --- | --- |
| Strict dimension 3 and 4 comparisons | [`SosExact`](Lean/SosExact.lean) |
| Simultaneous difference and Fourier constraints on a selected configuration | [`equality_regular`](Lean/GeoConditions.lean) |
| Full set of periods and the resulting motif | [`CryLattice`](Lean/CryLattice.lean), [`CirSupply`](Lean/CirSupply.lean) |
| Dimension conclusion or a pair of meshes with product four | [`Periodic.Dilation.analytic_alternative`](Lean/DilEndpoint.lean) |
| Fourier obstruction by strict product inequality | [`Sharpness.radial_mesh`](Lean/Sharpness/Radial.lean), [`Window.exclude`](Lean/ExpExclude.lean) |
| Independent arithmetic bound | [`independent_bound`](Lean/CutoffAndPatches.lean) |

For **all positive multiples of eight** and $r>0$ the last bound is

$$
\left(\frac{2(\lfloor d/24\rfloor+1)}{r^2}\right)^{d/2}\leq B_d(r).
$$

Equality holds precisely for 8 and 24. This is a separate assertion
about the LP alone. In particular [`Li.sixteen_lower`](Lean/Sharpness/LiSixteen.lean)
gives $B_{16}(\sqrt{2})\geq8$. The rank cases, including the strict
certificate comparisons and their infinite tails, are described
in [the rank section](paper/ranks.tex).

### Rigidity, stability and finite samples

A model is a translate of an orthogonal image of the covolume-one
$E_8$ or Leech lattice dilated to minimum distance $r$.

* [`sharp_configurations`](Lean/FullClassification.lean) characterizes
  periodic sharp sets and membership in the support of some stationary
  law of sharp intensity. [`VagueStationary.rigid_ae`](Lean/FullRigidity.lean)
  adds the almost sure statement. Support and stationarity refer to the
  [vague topology on counting measures](Lean/RgdVague.lean).
* [`centered_stability`](Lean/Verified.lean) is uniform over finite
  separated configurations. For each window radius, error and allowed
  positive fraction, one can choose a positive density slack and a
  radius threshold. Above that threshold a set in a ball meeting
  the density requirement has fewer than the allowed fraction of
  centers failing the two-way local comparison. An orientation can
  depend on the center. [`StbWitness`](Lean/StbWitness.lean) supplies
  arbitrarily large nonempty instances in both sharp dimensions.
* [`Stability.model_in_hull`](Lean/StbFixed.lean) fixes a single
  orientation along a sequence of translates of any sharp packing
  about centers tending to infinity. No global periodicity is imposed.

Put $u=B_d(1)^{1/d}$. The sample condition for $X=(u/r)S$ says that
for each $0<b<1$, $a>0$ and real $T$, there are $R>\max(0,T)$ and
an integer $n>b\,\mathrm{vol}(B_{R+a})$ with the following property.
For every $\varepsilon>0$ and real $D$, there is a center $x\in X$
and $n$ distinct centers in $X\cap B_R(x)$. All these points and $x$
have norm greater than $D$. The pairwise distances among the $n$ points
are at least $u$, and their squares are within **strictly less** than
$\varepsilon$ of even nonnegative integers.

[`Stability.inside_maximizer`](Lean/InsidePacking.lean) proves this
for **each** packing of upper density $B_d(r)$. The converse in
`Stability.equality_iff_inside` concerns equality of the optima, with
an existential quantifier over $S$. It gives no density conclusion
about the set producing the samples. The radius and cardinality precede
the accuracy quantifier in [the definition](Lean/InsideDefinition.lean).
The separate criteria for abstract approximate patches, even lattices
and small energy are in [`CutoffAndPatches`](Lean/CutoffAndPatches.lean).

## B. Conditional steps, conventions and cited inputs

* The conditions $d\geq3$, $r>0$ and all requirements on a packing,
  test, tolerance or probability law are part of the statements.
  No other mathematical conjecture or external estimate is an
  assumption of the classification.
* Intermediate implications are often stated with local hypotheses.
  In particular, an even-grid implication is not itself a derivation
  of the grid from equality. The proof proceeds through the selected
  configuration, the analytic alternative and the arithmetic bound.
  The sample corollary uses the classification and rigidity afterwards.
* [The source notices](NOTICE) and [references](paper/references.tex)
  credit the external proofs and numerical data. The adapted Lean
  sources, low-dimensional factors and analytical bounds are checked
  in this distribution. Solver accuracy and the supplementary Python
  calculations do not enter the Lean theorem as hypotheses.
* The trust base includes the pinned Lean kernel, standard axioms of
  Lean classical mathematics (`propext`, `Classical.choice` and
  `Quot.sound`), Mathlib and the usual build infrastructure.
  Making the correspondence between formal definitions and mathematical
  intent open to independent checking remains important.

## C. Open questions and limits

* The equivalence above makes no assertion about dimension 2. No
  packing optimum is computed in the excluded dimensions. The strict
  gap is qualitative there.
* The stability conclusion supplies no numerical function of the
  tolerance and no unique limiting orientation. Global rigidity of
  every deterministic maximizer is false. See
  [`Audit.cannot_drop_periods`](Lean/Refutations.lean).
* The sharp examples give Schwartz minimizers in dimensions 8 and 24.
  We make no assertion of Schwartz attainment in other dimensions.
  Merely deleting continuity and allowing
  arbitrary changes on a null set destroys the pointwise ratio,
  as proved in [`Extension.arbitrary_ratio`](Lean/LpoPoint.lean).
* Historical priority and external peer review are outside the scope
  of these checks.
