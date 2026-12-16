# Why one first pair can serve many targets

The extra results in [SharedPairs.lean](SharedPairs.lean) prove the two
assertions about shared first pairs in the abstract, with explicit (very
conservative) exponents. They also allow an arbitrary prescribed divisor
$d\le cH$. Counts are $X^{1-o(1)}$. The finer function $M$ and supplementary
residue tests in the body of the paper are outside this assertion.

## The main change from the manuscript

Fix a length and a first row of candidate pairs. Let $\mu$ be the probability
distribution on its successful starts. Fix one target $N$ and choose a
suitable second row. A positive lower bound on the average over these two
rows gives many first pairs for this target. To handle many targets we want
a much stronger conclusion. The set of first pairs with too few completions
should have tiny $\mu$-mass.

We can prove this by restricting $\mu$ to that set. If its mass is at least
$X^{-1/32768}$, its normalization still has all its atoms at most $Z/X$,
where $Z=X^{1/16384}$. The new estimate in
[Mixer](Analytic/Shared/Mixer.lean) works for *any* probability measure $f$
with that bound on a single first-row progression. It supplies a start with
many completions, contradicting the definition of the set. The proof uses
a count of divisors of differences in place of the high moments in §7.

## The two Fourier bounds

Write $x=\log X$, $L=\log x$, $u=\lfloor x/L^2\rfloor$ and let $Q$ be the
common modulus. All active denominators are squarefree products of primes
above $u$ and prime to $Q$. The minor-arc estimate already allows any two
probability measures with the required atom bound. For the major arcs we
distribute the cost of a nonzero rational Fourier coefficient between the two
rows. Put $K=18(k+2)^2$ and use the following weights on primes, extended by
multiplication to squarefree integers.

| Range | $\rho(p)$ | $\alpha(p)$ | $\beta(p)$ |
| --- | --- | --- | --- |
| $p\le x^{40}$ | $K/p$ | $1/(4K)$ | $4K^2/p$ |
| $p>x^{40}$ | $p^{-4/5}$ | $p^{-1/4}$ | $xp^{-11/20}$ |

[Twist](Analytic/Shared/Twist.lean) and [Inputs](Analytic/Shared/Inputs.lean)
bound the coefficient of the third-prime minorant at denominator $d$ by
$32\alpha(d)\beta(d)$. The extra $x$ allows us to sum over the deletion
labels. If there is no large prime in $d$, [Forced](Goldbach/Shared/Forced.lean)
keeps the small leakage estimate in the twisted second moment.

For the **second row**, [Box](Goldbach/Shared/Box.lean) and
[Right](Goldbach/Shared/Right.lean) give a weighted Bessel bound with
weights $\alpha(d)^2$. For a fixed rational $r$, sort $s$ by the denominators
of $s$ and $r-s$. Each class has cardinality at most their gcd. The
corresponding Schur row sum factors over primes. At a prime in the
denominator of $r$ the local bound is
$\alpha^2 p\rho+\alpha^2+p\alpha\rho\le1$. At another prime it is
$1+\alpha\rho$. The product of these latter factors is bounded.

For the **first row**, fix $d$ and enlarge the reduced numerators to all
numerators modulo $d$. This only increases a sum of squares. Orthogonality
gives $d$ times the probability that two independent starts have congruent
progression indices modulo $d$. Their difference must then be divisible
by $d$. For equal starts, the atom bound and $d\le Z^{16}$ make the
contribution negligible. For distinct starts put $m$ equal to their
absolute difference, so $1\le m\le X$. After weighting by $\beta(d)^2$ the
sum over nontrivial denominators is at most

$$
\prod_{p\mid m,\ p>u}(1+p\beta(p)^2)-1.
$$

This tends to zero uniformly. Below $x$ a dyadic partition and Chebyshev's
bound give $\sum_{u<p\le x}1/p=O(\log L/L)$. Above $x$ there are at most
$x/L$ prime divisors of $m$. In the largest range
$p\beta(p)^2=x^2 p^{-1/10}\le x^{-2}$. See
[Grid](Analytic/Shared/Grid.lean), [Left](Goldbach/Shared/Left.lean),
[Differences](Analytic/Shared/Differences.lean) and
[Control](Analytic/Shared/Control.lean). [Budget](Analytic/Shared/Budget.lean)
puts the two estimates together.

## Selecting the pairs

The same left distribution works for every target. A union bound over
$X^{1/65536}$ targets still leaves at least half its mass, hence a
near-linear number of first pairs. For a list of at most $X^{1/131072}$
lengths, repetitions allowed, choose the pairs independently. A union bound
over collisions and over sets of 65,537 failures gives positive probability
of a disjoint choice with at most 65,536 failures at any target. Repeating
one length 65,537 times gives a bounded list covering every target. Taking
each length once gives at most 65,536 exceptions at any target. These
constants are sufficient bounds with no optimality claim.

The final selection uses only finite products and sums. See
[Pool](Goldbach/Shared/Pool.lean), [Probability](Goldbach/Shared/Probability.lean),
[Lists](Goldbach/Shared/Lists.lean), and [Advance](Analytic/Shared/Advance.lean).
