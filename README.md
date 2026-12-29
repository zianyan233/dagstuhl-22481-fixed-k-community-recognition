# Recognizing communities is NP-complete for every fixed k ≥ 2: A reduction without a balance condition

[Zenodo DOI](https://doi.org/10.5281/zenodo.25751793)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Telle, Seminar 22481, §4.4, p. 122](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume12/issue11/22481/DagRep.12.11.109/DagRep.12.11.109.pdf#page=14). NP-completeness for every fixed k ≥ 2 without size promises, even on connected graphs. The two-group construction is followed by a center-and-private-leaves reduction.

[Telle，22481 §4.4，第 122 页](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume12/issue11/22481/DagRep.12.11.109/DagRep.12.11.109.pdf#page=14)。对每个固定 k ≥ 2 均证明 NP 完全，不指定各组规模，即使输入连通。先证二组情形，再用中心与私有叶子推广。

## Verification

Lean 4.37.0 Std: 24 axiom checks for ratio arithmetic, twin and core tests, rounding, module bounds gate counts and local inequalities for the k-group extension. The graph construction, derivation of the counts, reduction and complexity theorem are on paper. Integer regression on 834 canonical partitions and 584497 score cases.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Jan Arne Telle, k-Community, Dagstuhl Seminar 22481 §4.4, Dagstuhl Reports 12(11), p. 122](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume12/issue11/22481/DagRep.12.11.109/DagRep.12.11.109.pdf#page=14)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
