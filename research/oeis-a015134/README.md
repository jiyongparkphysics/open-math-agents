# A015134 proof companion

The Lean theorem `A015134.original_iff_nonexceptional` proves that the full Left to Solve statement is equivalent to strict growth of the Pisano period from \(p\) to \(p^2\) at every prime other than five. Whether a Wall–Sun–Sun prime exists remains open. The package includes unconditional proofs of Bartell’s twelve 2023 formulas, the six specified primes in his 2024 list, and Nutt’s lower bound. [Orbit-count argument](OrbitAnalysis.md) · [Final Lean theorem](lean/A015134Equivalence.lean) · [Official problem](https://lefttosolve.com/p/oeis-a015134)

## Rebuild and check the axioms

Use Python 3.9 or later and a Mathlib environment with Lean 4.33.1. The reference Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From the directory of that existing Mathlib checkout, run the following command, replacing the path with the location of the extracted script. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
lake env python /path/to/companion/build.py
```

The script compiles the bundled Lean modules into a fresh temporary directory, then prints and checks the axioms of the final equivalence and four component theorems. The verified declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Append `-j 2` to run two Lean processes concurrently.

## Official source provenance

The two official modules are byte-for-byte copies of the upstream files at commit `5bb2ccd0965a14ddb6967011638ef8591614ebfe`. The official statement contains the conjecture’s original `sorry`. The axiom audit checks that the proved equivalence and its components are independent of that placeholder.

| Module | Upstream source | Git blob |
|---|---|---|
| `OMAStatements.S_oeis_a015134` | [Conjecture and definitions](https://github.com/lefttosolve2/open-math-agents/blob/5bb2ccd0965a14ddb6967011638ef8591614ebfe/statements/oeis-a015134.lean) | `8b5451a4dab52a200293e30ffc94e639b9e0e2b6` |
| `OMAReductions.R_oeis_a015134_R1` | [Three-part reduction](https://github.com/lefttosolve2/open-math-agents/blob/5bb2ccd0965a14ddb6967011638ef8591614ebfe/reductions/oeis-a015134.R1.lean) | `c191b4d576ad7cd333caa72a71f4f6b882e5bbc6` |
