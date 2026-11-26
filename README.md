# Sharp additive bounds for multi-swap local search in metric dispersion

[Read the paper](manuscript.pdf) · [LaTeX source](manuscript.tex) · [Lean proofs](Dispersion.lean)

For a fixed-cardinality subset of a finite metric space, the objective is the sum of its pairwise distances and site rewards. If no exchange of up to p sites improves a configuration by more than η, the gap to a competitor at exchange distance r ≥ p is at most rη/p + εr(r−p)/2, where ε is the four-point defect. Complete bipartite metrics attain the bound. A second theorem gives an exact matching formula for the largest one-swap gap for a specified comparison when site rewards can vary.

## Reproduce the checks

Run `python verify.py` with Python 3. The script needs only the standard library. It checks all connected labelled graph metrics through five vertices for the specified rewards and separately evaluates bipartite sharpness examples.

With elan installed, run `lake update`, `lake exe cache get` and `lake build`. The project pins Lean and mathlib to v4.24.0. The CI workflow also inspects the axioms of the compiled results.

Lean verifies the pairwise defect estimate, finite summation, the scalar radius bound from the averaging inequality, and an algebraic sharpness identity. The manuscript supplies the combinatorial averaging, fixed-metric extremal construction, and reduction from the subset objective. The manuscript is a research draft with AI assistance and has not been peer reviewed.

[Prior-art check and limits of the novelty claim](PRIOR-ART.md)
