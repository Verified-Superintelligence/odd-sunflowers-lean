# Odd-sunflower-free families in Lean 4

Devin Liu · Verified Superintelligence, Inc. · [Paper and proof in ordinary mathematics](https://github.com/Verified-Superintelligence/odd-sunflowers/releases/tag/v1.0.0) · [Apache 2.0](LICENSE)

## Statements to audit

Start with [Challenge.lean](Challenge.lean). An odd-sunflower consists of at least two nonempty sets with each covered point occurring an odd number of times. We count multiplicities in a projection, but the global forbidden subfamily is a finite set of distinct members. Uncovered points have degree zero. An empty set can belong to the ambient family but cannot occur in a forbidden subfamily.

All three results are in the namespace `OddAdditive`.

* `apex_finite` gives an odd-sunflower-free family with at least $(11/2)^n/(4(n+1))$ members for every integer $n\ge 1$. The ground set has four points per block and one extra point, represented by `none`. In the construction used in the proof, this extra point belongs to every member of the family. The paper also proves the antichain property, which is omitted from this theorem's statement.
* `apex_liminf` bounds the lower limit of the Nth roots of the maximum family sizes below by $(11/2)^{1/4}$. Unused points extend the construction to all sufficiently large sizes.
* `apex_decimal` proves that the upper limit, called `Defs.muOdd`, exceeds the exact rational 1.531407. The paper cites the known existence of the limit. The formalization needs no such assumption and does not claim to prove convergence.

## Proof

A common point rules out every even-sized obstruction. On the other points, each block admits three singletons and four triples. All triples have the same binary label. For an odd-sunflower the label of the union in each block must be the sum of its labels modulo two. Restrict the words to the kernel of a binary matrix and retain maximal words. A forbidden subfamily would have a union still in the kernel, contradicting maximality.

Each singleton admits three enlargements but only one change of label. For words with t singleton blocks, t+1 random parity checks and a union bound suffice to keep at least a fraction $2^{-t}/4$ in expectation. Choosing the best layer yields the finite estimate. This existence argument gives no efficient deterministic construction at the stated rate.

[OddAdditive](OddAdditive.lean) contains the counting tools and definitions. [ApexCount](ApexCount.lean) specializes them. [ApexLift](ApexLift.lean) handles the common point and projected repetitions. [ApexRate](ApexRate.lean), [ApexBound](ApexBound.lean) and [ApexAll](ApexAll.lean) establish the comparisons, local enumeration and final results.

## Reproduction

Install Git, Bash and [elan](https://github.com/leanprover/elan). From the repository root run

    lake exe cache get
    bash check.sh

The toolchain is Lean 4.36.0. Keep the pinned Mathlib manifest. Initial setup requires network access. The script builds the project, checks seven axiom reports and replays the six proof-bearing modules with Lean's kernel, trusting imported dependencies. The permitted axioms are propext, Classical.choice and Quot.sound.

The three deliberate holes in Challenge specify the questions for Comparator. [Solution.lean](Solution.lean) imports a separate proof without those holes. [comparator.json](comparator.json) selects the three results. All five mathematical definitions are fixed in the Challenge. The shell script alone does not run Comparator.

## Sources and contributions

This is the substantive development accompanying Theorem 1 of the linked preprint. It ports an earlier private Lean development of the same result to the module system. Frankl, Pach and Pálvölgyi supplied the problem and the published 1.502148 benchmark. The counting argument is related to Tolhuizen's construction as described by Fang and Huang. See [formalization.yaml](formalization.yaml) for references. We make no claim of priority for formalizing the definitions.

Devin Liu conceived and directed the search for improvements to published extremal bounds at Verified Superintelligence, Inc. Anthropic Claude developed the central construction and proof during an AI-directed search. Claude and OpenAI Codex produced the Lean formalization. Codex assisted with literature review and verification and drafted the manuscript.

AI systems reviewed the work. No human peer review is claimed.
