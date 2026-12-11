# The Strong Chromatic Index of Outerplanar Multigraphs

The Lean development proves the exact extremal formula for the strong chromatic index and verifies the extremal examples and counterexamples. The main declaration is `OuterplanarStrong.exact_extremal_value`.

The project uses Lean 4.33.1 and Mathlib v4.33.1. See the [theorem map and audit instructions](lean/README.md) and [recorded audit](lean/LEAN-AUDIT.txt).

## Build and audit

~~~sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Audit.lean
~~~
