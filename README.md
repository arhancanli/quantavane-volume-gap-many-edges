# The volume gap in loop quantum gravity at vertices with four to seven edges

**Arhan Canli** (Quantavane). Preprint, December 2026, version 1.4: [`paper/main.pdf`](paper/main.pdf). Partly proved in Lean 4. Not peer reviewed.

In loop quantum gravity the volume of a region of space can take only certain values. Is there a smallest one above zero? The [first paper](https://github.com/arhancanli/quantavane-volume-gap) (version 2.0, proved in Lean 4)
showed: not for the volume operator of Ashtekar and Lewandowski, because of certain vertices with five edges. This paper asks which vertices have a gap and which do not.

**Results.** All for gauge invariant vertices, over all spins from ½ on.

- **Five, six or seven edges in general position, not all pointing into one half of space:** there is no smallest non-zero eigenvalue.
- **Four edges:** every non-zero eigenvalue of J₁·(J₂×J₃) is at least (2 j_max + 3)/(48√2) in modulus, for all spins.
- **All edges in one half of space:** decided except for nine classes of signs.
- **The undecided class at five edges (5.2, signs (2,2,2,0)), for part of the spins.** Let J be the spin of the edge common to its signs. Every non-zero eigenvalue of the operator (Q in the paper) is at least 0.36 in modulus for J = ½ and at least ¼ for J = 1, whatever the other four spins are.
  If one of the other four spins is ½, it is larger than 0.0405 (J + ½), for every J. In three further cases, (a), (b), (c) of Theorem 4 in the paper, it is at least (2J + 1)/π.
- **The cubic vertex and class 6.14, for many families of spins, but not for all.** Every non-zero eigenvalue is larger than 1.365 in modulus if the two spins on each axis are equal, and larger than 0.836 if one axis has the spins ½, ½, whatever the other four spins are (Theorem 6).
  New in version 1.4 (Theorem 7): for every number m there is a gap over all spins for which, on at least two of the three axes, the smaller one of the two spins is at most m.
  There are also explicit bounds that depend on the spins if the sum of the three smaller spins is an integer, and an explicit bound for a family in which the smaller spins grow without limit on all three axes: for the spins 3n, n on two axes and 7n, n on the third, every non-zero eigenvalue is at least 1.9 n in modulus.

| edges | classes of signs | zero | gap | no gap | undecided |
|---|---|---|---|---|---|
| 5 | 4 | 1 | 1 | 1 | 1 |
| 6 | 31 | 1 | 2 | 25 | 3 |
| 7 | 365 | 1 | 3 | 356 | 5 |

**What stays open.** The nine undecided classes (5.2; 6.7, 6.9, 6.14; 7.11, 7.16, 7.20, 7.30, 7.81) depend on two questions: the five-edge class 5.2 when the edge common to its signs has spin 3/2 or more and the other four edges have spin 1 or more, outside the cases (a), (b), (c) of Theorem 4,
and the cubic vertex, which is shown to be equivalent to class 6.14. A family of spins without a gap at the cubic vertex would need smaller spins that tend to infinity on at least two of the three axes, and further conditions that are listed after Theorem 7. Whether there is such a family is open; we do not claim a gap for all spins.
The numbers suggest a gap in both questions. For class 6.26, which has no gap, the operator has the same form as at the cubic vertex, with weights 1, 2, 1 in place of equal weights; so a proof for all spins cannot be one that also works for the weights 1, 2, 1. Eight and more edges are open too, except that both kinds of vertices exist for every number of edges from five on.

**What was known.** Brunnemann and Rideout ([arXiv 0706.0469](https://arxiv.org/abs/0706.0469), [0706.0382](https://arxiv.org/abs/0706.0382), 2007) found the gap at four edges, with a bound in leading order in the largest spin; new here is a bound for all spins.
For five to seven edges and the cubic vertex they have numerical results, corrected and extended in [1003.2348](https://arxiv.org/abs/1003.2348). There they found that the smallest non-zero eigenvalue at the cubic vertex grows with the largest spin, up to spin 5; the question whether this vertex has a gap comes from this work. We found no earlier proof for five or more edges. If you know one, please open an issue and it will be credited.

## Programs
The lists of classes and the 374 families of spins without a gap are finite computations in exact arithmetic, done twice with separately written code. Part (vi) of Theorem 7 depends on a third finite computation, the signs of the coefficients of 40 polynomials (`cubic_certificates.py`). `programs/README.txt` says how to run them; each ends with `ALL CHECKS PASSED`. The list for seven edges is in `programs/data/table_seven_edges.txt`.
The workflow [Checks](https://github.com/arhancanli/quantavane-volume-gap-many-edges/actions/workflows/checks.yml) runs all twelve programs on a GitHub machine.

## Checked by Lean
Part of the paper is proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-volume-gap-many-edges/actions/workflows/lean.yml) with a replay through Lean's kernel).

| Statement | Lean name |
|---|---|
| four edges: a lower bound for every non-zero eigenvalue, for all spins, linear in each spin | `QGVol.four_edges`, `QGVol.volume_gap_four` |
| for every number of edges from 4 on, a vertex in general position with a gap, where the operator is not zero | `QGVol.gap_every_N_full` |
| for every number of edges from 5 on, a vertex in general position without a gap | `QGVol.no_gap_every_N` |
| the exact small eigenvalues in classes 6.4 and 7.4 | `QGVol.class64`, `QGVol.class74` |

Not in Lean: the theorem that five to seven edges not in a half-space never have a gap (for five edges it is proved in Lean in the first paper), the tables of classes, the four-edge bound with the harmonic number, the classes 6.26, 7.10 and 7.38, all bounds for the class 5.2 (Theorem 4, with the parts (ii) and (iii) that are new in version 1.3) and for the cubic vertex (Theorem 5, Theorem 6, which is new in version 1.3, and Theorem 7 with Section 8, which are new in version 1.4). These rest on the proofs in the paper and on the programs.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
