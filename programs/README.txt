Programs for "The volume gap in loop quantum gravity at vertices with four to seven edges" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-volume-gap-many-edges

Python 3 with numpy and python-flint (pip install numpy python-flint). Run them from the top folder of the repository.
A "class" is an orbit of the numbers tau under numbering of the edges and a global sign (31 at six edges, 365 at seven); an "orbit" is an
orbit of the sign vectors themselves (32 and 381).

First set. volume_tools.py holds the common functions.

1. python3 programs/sign_classes.py              about 40 seconds, integers
   Builds all sign vectors for 5, 6, 7 edges from the Grassmann-Pluecker relations, their orbits and classes, and compares them with
   data/classes.json (every orbit with integer tangents); half-space test; counts by result.
   Last line: ALL CHECKS PASSED

2. python3 programs/no_gap_certificates.py       about 5 seconds, exact
   The 374 families of spins with two or three large spins: exact polynomials c_k0, c_(k0+2) and their degrees. Prints the six-edge list and
   compares the seven-edge list with data/table_seven_edges.txt.
   Last line: ALL CHECKS PASSED

3. python3 programs/merging_and_half_turn.py     about 5 seconds, integers; the last test is numerical
   Which classes merge to fewer edges, and to what; the half-turn that takes the cubic vertex to class 6.14, on tau and on the operator.
   Last line: ALL CHECKS PASSED

4. python3 programs/proof_checks.py              about 20 seconds, fractions and double precision
   The formulas and bounds of the proofs: four edges, class 6.26, the Pell families, class 5.2 with common spin 1/2 and 1 (part (i) of
   Theorem 4), the cubic vertex (Theorem 5).
   Last line: ALL CHECKS PASSED

Second set. Written separately, with its own operator (second_operator.py); it shares only the data files with the first set.

5. python3 programs/second_counts.py             about 10 seconds
   Numbers of sign vectors, orbits and classes. Orbits are compared by 64-bit hash values.
   Last line: ALL CHECKS PASSED

6. python3 programs/second_certificates.py       about 5 seconds, exact
   All 374 certificates again, by another reduction and another test of the degrees; eight random classes against the operator built from
   the spin matrices.
   Last line: ALL CHECKS PASSED

7. python3 programs/second_formulas.py           about 5 seconds, double precision
   The formulas against the operator built from the spin matrices, and the spins printed in Table 1 of the paper.
   Last line: ALL CHECKS PASSED

Class 5.2 for every common spin. Written separately from both sets, with its own operator; standard library and numpy only.

8. python3 programs/class52_check.py             about 5 seconds, fractions and double precision
   Parts (ii) and (iii) of Theorem 4: the matrix elements against the operator built from the spin matrices, the factorisation, the
   spectrum of X, the reduction to a triangular matrix, its explicit inverse and the bound 15.7, both bounds on grids of spins, and the
   numerical values printed at the end of Section 6 and in Section 10.
   Last line: ALL CHECKS PASSED

The cubic vertex. Written separately, with its own operator; standard library and numpy only.

9. python3 programs/cubic_check.py               about 5 seconds, integers and double precision
   Theorem 6 and Section 7: the half-turn on the fifteen numbers tau and as an identity of matrices, the spectrum of X and the function D,
   the factorisation against the operator built from the spin matrices (cubic vertex, classes 6.14 and 6.26), every part of the theorem and
   the steps of its proof on all spins with 2j <= 6 and on random larger ones, the list (O1), (O2) of open spins, the weights 1,2,1 of
   class 6.26, and the numerical values printed in Sections 2 and 7.
   Last line: ALL CHECKS PASSED

The cubic vertex with protruding axes (Theorem 7 and Section 8). Written separately from program 9; numpy, and python-flint for program 10.

10. python3 programs/cubic_certificates.py       about 20 seconds, exact; one comparison in double precision
   Part (vi) of Theorem 7: for 40 families of spins the determinant of 1 - Z on one side of a face, as a polynomial in the differences of the
   spins. The degree is bounded in the paper beforehand, so the values on a finite grid determine the polynomial; all coefficients at the
   points named in the paper have one sign. Control: with the value 3 in place of 1 this fails. With the argument 2 only the spins up to 1.
   Last line: ALL CHECKS PASSED

11. python3 programs/protruding_check.py         about 2 seconds, fractions and double precision
   The lemmas and propositions of Sections 8.1 to 8.7 and the bounds of parts (ii), (iii), (iv), (vi) of Theorem 7 at random spins: the
   identity (19), the functions outside a face, the dimensions, the commuting projections, one and several faces, the overlap on a plane,
   the interpolation lemma. Control: with the weights 1,3,1 the projections do not commute.
   Last line: ALL CHECKS PASSED

12. python3 programs/multiplier_check.py         about 3 seconds, fractions and double precision
   Section 8.8: the multiplier identity in exact fractions, with a control, Theorem 41, Corollary 42, and part (vii) of Theorem 7 against
   the smallest eigenvalue (exact for n = 1, 2).
   Last line: ALL CHECKS PASSED

Large spins of a fixed shape (Section 8.9). Written separately; standard library and numpy only.

13. python3 programs/large_spins_check.py        about 1 second, fractions and double precision
   The two examples (3n,2n on every axis; 3n,2n on two axes and n+1,1 on the third): for n = 1 the number of zero modes and an interval for
   the smallest non-zero eigenvalue, exact by rank and inertia; for n = 1, 2, 3 in floating point from the matrix elements. One face with real
   differences of the spins: constant number of zero modes, the path of the proof. The formulas for the motion and its contacts for the three
   kinds of limit shapes. The bound for D^2; closed spins with some d = 0 are in Theorem 6. Controls: a wrong interval, the weights 1,2,1, and shapes with G_f < 0.
   Last line: ALL CHECKS PASSED

The parts (i) and (v) of Theorem 7 and the Theorems 43 and 45 have constants that are not computed; no program tests them as a whole.

Programs 1, 2, 3 and 10 are part of proofs: 1, 2 and 3 of the lists, 10 of part (vi) of Theorem 7. The other theorems are proved in the paper by hand.
