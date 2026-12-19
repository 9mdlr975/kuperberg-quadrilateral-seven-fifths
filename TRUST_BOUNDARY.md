# Trust boundary and verification record

## What Lean proves

The [solution](KuperbergQuadrilateral/Solution.lean) and the separate [challenge](KuperbergQuadrilateral/Challenge.lean) have the same theorem signature.

```lean
theorem kuperberg_quadrilateral_bound
    (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : Convex ℝ K)
    (hc : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (7 / 5) * volume K
```

The four points need not be distinct. All 105 constants in the elaborated theorem type come from outside this project. The statement uses `MeasureTheory.volume` for planar area. The [comparator configuration](comparator.json) names one theorem and no definition holes.

The [statement check](BUILD_VERIFICATION.md#check-the-reference-statement) proves `Iff.rfl` against [the reference inequality](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2610.08168/KuperbergQuadrilateral.lean) after substituting `7 / 5` for `3 / √5`. It also applies the solution directly at both types. The conjectured sharp factor, equality cases, restrictions on side directions and historical priority remain outside the formal claim.

## Axioms and certificate

The main theorem and both strict numerical comparisons depend on exactly `[propext, Classical.choice, Quot.sound]`. The 14 library modules contain no proof placeholders, added axioms, unsafe declarations or compiler-based proof shortcuts. The isolated challenge has one intentional `sorry`. Its `sorryAx` is absent from the solution export.

The [certificate](KuperbergQuadrilateral/Certificate.lean#L1182) in `KuperbergQuadrilateral.Cert` adds 574 products of linear forms, 39 geometric inequalities and 8 squares. All 621 weighted terms would be nonnegative if all six trapezoids failed the area test. Bounding the nonconstant monomials between zero and one gives an integer upper bound of `-6233119534680082430560`. The theorem `KuperbergQuadrilateral.Cert.Data.check` proves this integer bound by `decide +kernel`. Lean reports that it depends on no axioms. No subdivision, floating-point result or external solver is needed to check it.

## Cold replay on 19 December 2026

The project build directory was absent at the start. Mathlib and its dependencies used cached artifacts. All nine Git checkouts matched the URLs and revisions in [the manifest](lake-manifest.json), whose SHA-256 was `e55a7d15c1557852eeea193167fffe84153469ea5e284f77191805f9fa05d7b4` before and after the run.

The run used arm64 macOS, Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Steps ran in sequence with `LEAN_NUM_THREADS=2`, `OMP_NUM_THREADS=2`, `RAYON_NUM_THREADS=2` and two workers for Nanoda and both verified comparisons. Times measure elapsed seconds on a monotonic clock. Each row records a separate process.

| Check | Seconds | Exit | Evidence |
| :-- | --: | --: | :-- |
| `lake --wfail build` | 16.668248000 | 0 | 5,379 jobs, 14 library modules, 0 warnings and 0 errors |
| `lake env leanchecker -v KuperbergQuadrilateral` | 20.848839375 | 0 | All 14 modules replayed |
| `lake build KuperbergQuadrilateral.Challenge` | 4.558025250 | 0 | 5,326 jobs, one warning for the intentional `sorry` |
| `leanexport` | 5.314527875 | 0 | Challenge closure |
| `leanexport` | 7.319508167 | 0 | Solution closure |
| `lake comparator` | 37.139673833 | 0 | Statement, axioms, Lean and Nanoda 0.4.31 accepted |
| `leanchecker-paranoid --from-export` | 23.910884042 | 0 | Solution accepted |
| `lean4lean --import` | 27.379003792 | 0 | 37,785 non-axiom declarations checked |
| `con-ron --verified --jobs=2 --compare` | 9.022522958 | 0 | Theorem justified |
| `con-leche --verified --jobs=2 --compare` | 13.031077875 | 0 | Theorem justified |
| `lake env lean --stdin` | 1.374704333 | 0 | Definitional equality, direct applications and axiom checks |
| `Lake.Manifest.load?` | 0.607654875 | 0 | Resolved `KuperbergQuadrilateral` |

The six kernels are Lean, Nanoda, `leanchecker-paranoid`, `lean4lean`, `con-ron` and `con-leche`. The build and ordinary `leanchecker` replay both use Lean's kernel.

The bundled `lean4lean` accepted the solution export with `--import`. In a separate diagnostic, `lake env lean4lean` tried to read the compiled `.olean` files directly, reported `incompatible header` for all 15 and exited 1. Use the export command above to reproduce the successful check.

### Exports

The bundled `lean4export` 3.1.0 produced the following NDJSON files in format 3.1.0. Counts include the axiom records.

| Export | Lines | Declarations | Axioms | SHA-256 |
| :-- | --: | --: | --: | :-- |
| `challenge.ndjson` | 3,011,921 | 29,584 | 4 | `2995d11eb5ba5f034ee66fa2b65a79caabc625458e901385f444134145a1b7ef` |
| `solution.ndjson` | 4,448,994 | 37,788 | 3 | `652a6545cf10793ed259e8a16eda018e952f3cd86ca694f171449067677f9617` |

## What a reader must trust

- The theorem expresses the intended geometric statement, including the convention on repeated vertices. The measurement and convexity definitions are Mathlib's.
- Source verification depends on the compiler, imported libraries and Lean kernel. Independent replay checks the exported declarations. It still depends on faithful export and a sound checker. None of the checkers establishes the mathematical intent of the statement.
- The local macOS comparison used both exports from this cold run and `--inadvisably-no-sandbox`. The comparator checked statement equality and the permitted axioms, then ran Lean and Nanoda. It skipped its own builds and exports. The [replay instructions](BUILD_VERIFICATION.md) document the temporary Nanoda worker limit. A sandboxed Linux run requires Bubblewrap.

## Source checks

The [pinned Palomar source checker](https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/scripts/source_requirements.py) and Lean's `--deps-json` parser both recognized all 15 modules. Every file starts with `module` on line 1. The [module guide](BUILD_VERIFICATION.md#module-guide) accounts for 5,473 physical lines, with 5,445 in the library and 28 in the challenge.

The largest file, `Certificate.lean`, has 2,726 lines against a 10,000-line limit. The 856-byte challenge falls within its separate 1,000-line and 100 KiB limits. These checks cover the local sources. Hosted Palomar preflight is a separate step.
