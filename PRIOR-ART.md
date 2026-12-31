# Sources and scope

Literature and public-code check conducted on 2026-12-31. The reference for table numbers and conventions is **arXiv:2503.23196v1**. Section and theorem numbers can differ in the journal edition.

## Primary sources

1. Éric Sopena, [*i-Mark: A new subtraction division game*](https://arxiv.org/abs/1509.04199), *Theoretical Computer Science* 627 (2016), 90–101. This introduces the game and treats several single-divisor families. It includes a game with subtraction set $\{1,2\}$ and the single divisor 2.
2. Oren Friman and Gabriel Nivasch, [*Some i-Mark games*](https://arxiv.org/abs/2007.00721), *Theoretical Computer Science* 885 (2021), 116–124. It includes gap bounds in the game $\{1\},\{2,3\}$.
3. Gabriel Nivasch and Oz Rubinstein, [*A convergence technique for the game i-MARK*](https://doi.org/10.1016/j.tcs.2025.115557), *Theoretical Computer Science* 1057 (2025), 115557. See the [preprint](https://arxiv.org/abs/2503.23196), [definition of convergence](https://arxiv.org/pdf/2503.23196#page=3), [two-divisor theorem](https://arxiv.org/pdf/2503.23196#page=6), [Table 1](https://arxiv.org/pdf/2503.23196#page=8) and [concluding remarks](https://arxiv.org/pdf/2503.23196#page=9).

The game, convergence method, numerical targets and a reset argument using positions with no division moves are due to prior work. The preprint proves uniform convergence for subtraction by one with two divisors. It gives six explicit upper bounds for such games, and reports experimental maxima for starts through $10^6$. The mathematical contribution here is a collection of proofs, extensions and exact lower bounds. The [note](NOTE.md) states them in detail.

## Nearby public formalizations

- [Restricted convergence in i-Mark({1,3},{2,3})](https://github.com/keithhb33/math-finds/tree/a28bf9380850c76b3059abadd0c51b94acd8ad1b/problems/imark-sharp-convergence) reports an optimal bound of 23 for a special choice of starts and restricted seeds. That game has no uniform bound under the unrestricted legal-seed convention. We do not claim that result.
- [Grundy-value-three gaps](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/results/imark-grundy-three-gap) reports an optimal gap of 240 in the game with subtraction by one and divisors 2 and 3. A bound on gaps between occurrences of a particular value measures a different quantity from the time for guesses to agree.

The source in this repository was written independently. No Lean implementation or certificate data was imported from those projects.

## Search and limitations

The search covered the source papers and their references, arXiv and web searches, indexed GitHub code and issues, and the beginning of the two-subtraction sequence in an OEIS-focused search. Search terms included `i-Mark` with `convergence`, `sharp`, `Nivasch`, `Rubinstein`, `arbitrary divisor set`, `Grundy`, `valuation`, `Lean`, the specific sets $\{2,3,5\}$ and $\{1,2\},\{2,3\}$, and the prefix `0,1,2,0,1,2,3,0,2,1,0,2,4,0,1,3`.

No matching proof of the full set of eleven optimal constants, the general coprimality criterion or the explicit two-subtraction formula was located in the material checked. Indexes miss sources, unpublished work and differently worded results. No claim of worldwide priority, award or peer review is made. A formal checker can verify the statement encoded in the files. A reader must still compare that statement with the intended mathematical question.

The eleven-row theorem excludes four rows of Table 1. Two are the non-convergence results of [NR, `5], formalized here in [Negative.lean](IMark/Negative.lean). The other two have starred experimental values for $S=\{1,4\}$ or $\{2,3\}$ with $D=\{2,3\}$. The authors explicitly caution that the starred measurements grow with the search range. The [larger witnesses](IMark/Starred.lean) in this repository confirm that caution, leaving the existence of finite uniform bounds undecided.
