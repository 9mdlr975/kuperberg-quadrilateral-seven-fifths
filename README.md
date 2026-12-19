# A seven-fifths bound for Kuperberg's quadrilateral conjecture

**Chris Heddon** · Lean 4.37.1 · [Apache 2.0](LICENSE)

Every compact convex set $K$ in the Euclidean plane with nonempty interior lies in a quadrilateral $Q$ satisfying

$$
\operatorname{area}(Q) \leq \frac{7}{5}\,\operatorname{area}(K).
$$

Here $Q$ is the convex hull of four points. Repeated points are allowed, so a triangle also qualifies.

The new upper bound **7 / 5 = 1.40** improves the [previous record of 141 / 100 = 1.41](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000045&version=1) by exactly $1/100$. Toru Tanaka registered that bound with Palomar on 5 December 2026. [W. Kuperberg conjectured in 1983](https://eudml.org/doc/141310) that the sharp factor is $3/\sqrt{5} \approx 1.34164$. That sharper inequality remains open.

## Main theorem

[`KuperbergQuadrilateral.kuperberg_quadrilateral_bound`](KuperbergQuadrilateral/Solution.lean) proves the enclosure bound. The same file proves the strict comparisons with $141/100$ and $(1-26/10^8)\sqrt{2}$.

The statement follows Conjecture 1.1 in [Viktor Vígh's *A note on Kuperberg's quadrilateral conjecture*](https://arxiv.org/abs/2610.08168). After replacing only `3 / √5` by `7 / 5`, the inequality in Google DeepMind's [`FormalConjectures/Arxiv/2610.08168/KuperbergQuadrilateral.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2610.08168/KuperbergQuadrilateral.lean) matches the challenge by definitional equality (`Iff.rfl`). The proof places no restrictions on the directions of the sides.

## Proof

1. **Normalize the body.** An [affine change of coordinates](KuperbergQuadrilateral/Normalization.lean) preserves the area ratio. Test the unit square, two axial trapezoids and a [quadrilateral formed by supporting lines](KuperbergQuadrilateral/SideQuad.lean).
2. **Bound the remaining case.** If all four tests fail, the normalized area $k$ satisfies $7/10 < k < 5/7$. Adjoining the four side midpoints and taking the [convex hull](KuperbergQuadrilateral/MidpointHull.lean) gives a larger body of area less than $143/200$.
3. **Test six directions at once.** If all six enclosing trapezoids had area at least $97999/100000$, a weighted sum of nonnegative quantities would have a strictly negative upper bound. A [single exact quadratic certificate](KuperbergQuadrilateral/Certificate.lean) proves this contradiction with **621 terms and zero branch-and-bound subdivisions**. Lean checks the integer identity with `decide +kernel`.

One trapezoid therefore has area below $97999/100000 < 49/50 < (7/5)k$. It contains the enlarged body and hence the original one.

## Reproduce the proof

From the repository root with Elan installed, run

```sh
export LEAN_NUM_THREADS=2 OMP_NUM_THREADS=2 RAYON_NUM_THREADS=2
lake exe cache get
lake --wfail build
lake env leanchecker -v KuperbergQuadrilateral
lake env lean --stdin <<'LEAN'
import KuperbergQuadrilateral
#check KuperbergQuadrilateral.kuperberg_quadrilateral_bound
#print axioms KuperbergQuadrilateral.kuperberg_quadrilateral_bound
#print axioms KuperbergQuadrilateral.Cert.Data.check
LEAN
```

The main theorem uses exactly `[propext, Classical.choice, Quot.sound]`. The integer calculation `KuperbergQuadrilateral.Cert.Data.check` uses no axioms. The proof library has no placeholders. The separate [challenge](KuperbergQuadrilateral/Challenge.lean) contains one intentional `sorry` for the comparator and is excluded from the default build.

For a sandboxed comparison, use a fresh checkout on Linux as an unprivileged user with Bubblewrap installed.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json --json
```

## Six kernel checks

All six kernels accepted the proof in a cold local run on 19 December 2026. The default build completed with zero warnings and zero errors. The comparator accepted the two exports and checked the statement and allowed axioms.

| Kernel | Local check | Result |
| :-- | :-- | :-- |
| Lean | Warning-free library build, replay of 14 modules and comparator | Accepted |
| Nanoda 0.4.31 | Comparator on the exported solution | Accepted |
| `leanchecker-paranoid` | Solution export | Accepted |
| `lean4lean` | 37,785 non-axiom declarations | Accepted |
| `con-ron` | Verified challenge and solution comparison | Justified |
| `con-leche` | Verified challenge and solution comparison | Justified |

[Trust boundary](TRUST_BOUNDARY.md) records the statement, timings, export hashes and limits of local verification. [Build verification](BUILD_VERIFICATION.md) gives the replay commands and a guide to the proof. [Formalization metadata](formalization.yaml) lists the sources and result declaration.

**Source checks.** All 15 files start with `module` and pass the [local Palomar source checks](TRUST_BOUNDARY.md#source-checks). The 14 library files contain 5,445 lines. The separate challenge adds 28 lines (856 bytes), for 5,473 lines in total. See [the module guide](BUILD_VERIFICATION.md#module-guide) for individual counts.

## Authorship and assistance

Chris Heddon directed the work and maintains this repository. AI assistants helped develop the proof, construct the certificate, formalize the argument in Lean, check the result and prepare the documentation. The proof and certificate can be checked without an AI service.
