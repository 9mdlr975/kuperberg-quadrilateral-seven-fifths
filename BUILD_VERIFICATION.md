# Reproducing the seven-fifths bound

The [trust boundary](TRUST_BOUNDARY.md) gives the measured results. The instructions below reproduce the two proof exports and their comparison using the tools shipped with Lean 4.37.1.

## Build and replay

Start in a fresh checkout with Elan installed. The Mathlib cache supplies dependencies. The project itself starts with no build outputs.

```sh
set -eu
export LEAN_NUM_THREADS=2 OMP_NUM_THREADS=2 RAYON_NUM_THREADS=2
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake exe cache get
test ! -e .lake/build
lake --wfail build
lake env leanchecker -v KuperbergQuadrilateral
lake build KuperbergQuadrilateral.Challenge
```

On 19 December 2026 the cold build completed without warnings or errors, and Lean replayed all 14 library modules. The challenge imports only Mathlib modules for convex hulls and Euclidean volume. Its separate build emits one expected warning for the comparator placeholder. The library never imports the challenge.

## Check the reference statement

The reference is the inequality in [Google DeepMind's formal conjecture](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2610.08168/KuperbergQuadrilateral.lean), Git blob `04f7e76511a1625201b05c9b856a67a2da43cb36`. The first proposition below replaces the conjectured constant by `7 / 5`. The second spells out the plane as in the [challenge](KuperbergQuadrilateral/Challenge.lean). The final two theorems use the proof directly at each type.

```sh
lake env lean --stdin <<'LEAN'
import KuperbergQuadrilateral
open MeasureTheory
namespace StatementCheck
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def reference : Prop :=
  ∀ (K : Set Plane) (_hK : Convex ℝ K) (_hc : IsCompact K)
    (_hi : (interior K).Nonempty),
    ∃ q : Fin 4 → Plane, K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (7 / 5) * volume K
def challenge : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2)))
    (_hK : Convex ℝ K)
    (_hc : IsCompact K)
    (_hi : (interior K).Nonempty),
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (7 / 5) * volume K

theorem same : reference ↔ challenge := Iff.rfl
theorem solves_reference : reference := KuperbergQuadrilateral.kuperberg_quadrilateral_bound
theorem solves_challenge : challenge := KuperbergQuadrilateral.kuperberg_quadrilateral_bound
#print axioms same
#print axioms solves_reference
#print axioms solves_challenge
end StatementCheck
#print axioms KuperbergQuadrilateral.kuperberg_quadrilateral_bound
#print axioms KuperbergQuadrilateral.seven_fifths_lt_141
#print axioms KuperbergQuadrilateral.seven_fifths_lt_sqrt_two
#print axioms KuperbergQuadrilateral.Cert.Data.check
#check KuperbergQuadrilateral.Cert.Data.check
LEAN
```

The main theorem uses exactly `[propext, Classical.choice, Quot.sound]`. The calculation `KuperbergQuadrilateral.Cert.Data.check` uses no axioms and gives the integer bound `-6233119534680082430560`.

## Export the comparison targets

Continue in the same shell. The target order follows `compareIt` in the pinned Lean release's [Lake comparator](https://github.com/leanprover/lean4/blob/v4.37.1/src/lean/lake/Lake/CLI/Check.lean). It includes the quotient primitives, theorem, allowed axioms and kernel constants. Exporting the theorem alone would produce different files.

```sh
out="$(mktemp -d)"
theorem=KuperbergQuadrilateral.kuperberg_quadrilateral_bound
export_proof() {
  lake env leanexport "$1" -- Quot Quot.mk Quot.lift Quot.ind "$theorem" \
    propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList \
    Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam \
    semiOutParam outParam
}
export_proof KuperbergQuadrilateral.Challenge > "$out/challenge.ndjson"
export_proof KuperbergQuadrilateral.Solution > "$out/solution.ndjson"
shasum -a 256 "$out/challenge.ndjson" "$out/solution.ndjson"
```

## Compare and replay the exports

Use this local mode only for trusted sources. It runs without a process sandbox. See the [Linux instructions](README.md#reproduce-the-proof) for sandboxed verification.

The Lake comparator bundled with Lean 4.37.1 writes a four-thread setting for Nanoda. To reproduce the two-worker run, the following small launcher changes only `num_threads` in a temporary copy of the generated JSON. It executes the bundled binary with that copy. The repository configuration and the exports stay unchanged.

```sh
export REAL_NANODA="$(lean --print-prefix)/bin/nanoda_bin"
mkdir "$out/bin"
cat > "$out/bin/nanoda_bin" <<'PYTHON'
#!/usr/bin/env python3
import json, os, pathlib, sys
config = json.loads(pathlib.Path(sys.argv[1]).read_text())
config["num_threads"] = 2
limited = pathlib.Path(__file__).parent / "two-workers.json"
limited.write_text(json.dumps(config))
binary = os.environ["REAL_NANODA"]
os.execv(binary, [binary, str(limited)])
PYTHON
chmod 700 "$out/bin/nanoda_bin"
PATH="$out/bin:$PATH" lake comparator --config=comparator.json \
  --challenge-from-export="$out/challenge.ndjson" \
  --solution-from-export="$out/solution.ndjson" \
  --inadvisably-no-sandbox --json
leanchecker-paranoid --silent --from-export "$out/solution.ndjson"
lean4lean --import "$out/solution.ndjson"
con-ron --verified --jobs=2 --compare "$out/challenge.ndjson" "$out/solution.ndjson"
con-leche --verified --jobs=2 --compare "$out/challenge.ndjson" "$out/solution.ndjson"
```

A successful comparator report has `judgement` set to `accepted`. It marks builds and exports as skipped because the preceding steps supplied both files. In the [cold run](TRUST_BOUNDARY.md#cold-replay-on-19-december-2026), Lean and Nanoda accepted the comparison, `leanchecker-paranoid` accepted the solution, and `lean4lean` checked 37,785 non-axiom declarations. Both `con-ron` and `con-leche` reported the theorem justified by the solution.

## Input integrity

| File | SHA-256 |
| :-- | :-- |
| `KuperbergQuadrilateral/Challenge.lean` | `4b0945acda9ee3c6dfaf2fe874aed8682cfdc76ed0d475c1b24805ef5397230e` |
| `KuperbergQuadrilateral/Solution.lean` | `d22ca260ecf7ae4bdabd0af6f75ecba82003b8a6f7a0fa7880b8935ae34ef6e1` |
| `KuperbergQuadrilateral/Certificate.lean` | `f40884f17c7a8a2794c4ba2fe8083c3445334d9e55c70a4913a47fe20183dab8` |
| `comparator.json` | `cf964cf3f54fca1c1c42a0983b05709cbda436a722990b32654d6a502e2b2be6` |
| `lean-toolchain` | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| `lakefile.toml` | `003cdc13c9801c8ea367d0a089ddb1c7cdccaf56852ec97bcd567b89277ceb55` |
| `lake-manifest.json` | `e55a7d15c1557852eeea193167fffe84153469ea5e284f77191805f9fa05d7b4` |

## Module guide

All 15 files start with `module`. The 14 library files contain 5,445 physical lines, including comments and blanks. The challenge adds 28 lines (856 bytes), for **5,473 lines** in all.

| File | Lines | Role |
| :-- | --: | :-- |
| [`PolyArea.lean`](KuperbergQuadrilateral/PolyArea.lean) | 512 | Proves determinant scaling, additivity across cuts, triangle and quadrilateral formulas, finite triangulation sums, and trapezoid area including collapsed bases. |
| [`Normalization.lean`](KuperbergQuadrilateral/Normalization.lean) | 254 | Maximizes the determinant on four copies of the body, normalizes the frame, reflects the coordinates, and transports volume and enclosures to the Euclidean plane. |
| [`Trapezoids.lean`](KuperbergQuadrilateral/Trapezoids.lean) | 278 | Constructs supporting lines for an arbitrary nonzero normal, computes middle-chord area, proves monotonicity, and derives both hexagon bounds. |
| [`SideQuad.lean`](KuperbergQuadrilateral/SideQuad.lean) | 346 | Inscribes the contact octagon, computes the four support intersections, and proves the exact area identity and the upper bound of twice the squared body area. |
| [`MidpointGrowth.lean`](KuperbergQuadrilateral/MidpointGrowth.lean) | 266 | Bounds the area added by the four side midpoints, including the case of a segment that ends before the opposite edge of a covering triangle. |
| [`CapAreas.lean`](KuperbergQuadrilateral/CapAreas.lean) | 147 | Partitions the enlarged body, computes the absolute Jacobian of 8, and proves the lower bound from the frame contacts. |
| [`CapSigns.lean`](KuperbergQuadrilateral/CapSigns.lean) | 134 | Proves the signed two- and three-point area inequalities by cutting and interpolation, allowing any order and repeated contacts. |
| [`CapSupports.lean`](KuperbergQuadrilateral/CapSupports.lean) | 174 | Attains the three support depths in each cap and orders the corners by reflections and coordinate interchange. |
| [`MovingChords.lean`](KuperbergQuadrilateral/MovingChords.lean) | 191 | Locates the endpoints in the opposite pair of caps and computes the middle-chord areas in all six directions. |
| [`Certificate.lean`](KuperbergQuadrilateral/Certificate.lean) | 2,726 | Defines `KuperbergQuadrilateral.Cert.WeightedSum` and checks the integer bound with `Cert.Data.check`. Uses eight active pair rows and 26 active triple rows. |
| [`MidpointHull.lean`](KuperbergQuadrilateral/MidpointHull.lean) | 296 | Constructs the 40 scalar coordinates, proves feasibility, establishes the strict area budget, and obtains an enclosure below 97999/100000. |
| [`Solution.lean`](KuperbergQuadrilateral/Solution.lean) | 56 | Combines the candidates, proves the frozen statement, and establishes both strict numerical comparisons. |
| [`Sanity.lean`](KuperbergQuadrilateral/Sanity.lean) | 61 | Verifies convexity, compactness, nonempty interior, and unit volume for the square. Applies the theorem and prints its dependencies. |
| [`KuperbergQuadrilateral.lean`](KuperbergQuadrilateral.lean) | 4 | Imports the solution and the unit-square check. |
| [`Challenge.lean`](KuperbergQuadrilateral/Challenge.lean) | 28 | States the same theorem for the comparator, separately from the proof library. |
