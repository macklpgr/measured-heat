# Concavity of measured heat

Mack Grenfell · 30 December 2026 · [Paper](paper/main.pdf) · [TeX](paper/main.tex)

Send heat through a network and measure how much reaches a detector. Multiply the negative logarithm of this reading by the elapsed time. As a function of time squared, the result is concave. The finite theorem gives the best possible constant in a second derivative inequality proposed by Mert Sağlam.

Theorem 1 treats nonnegative unit vectors and a symmetric generator with nonnegative off-diagonal entries and nonpositive largest eigenvalue. The logarithmic statement needs a positive reading. A separate communication result uses minimum cost over protocols and a lower-bound constant uniform in the error. The printed maximum in the source would allow unbounded padding.

## Formal proof

[Lean 4.37.1](lean/README.md) proves the finite concavity and derivative bounds, including the substochastic conjecture with an explicit zero-measurement alternative. The proof uses a [direct argument](lean/Proof.md) with the matrix exponential. The [audit](lean/audit-output.txt) records 15 declarations and kernel replay. Sharpness, the general semigroup extension and the communication result remain written arguments.

## Checking the paper

Numerical tests compare heat measurements on finite matrices. They do not certify concavity for all inputs or verify the communication protocol. Run `python3 -B check/checks.py` with Python 3.11 or later and NumPy and SciPy. Compare with [the recorded output](check/output.txt). To rebuild the paper, run `cd paper && tectonic main.tex`.

## Questions for reviewers

Can the variational identity be derived independently, including the endpoint terms and the limit as some coordinates vanish? The communication claim can be checked separately from the heat theorem. Corrections and references to earlier work are welcome in [Issues](https://github.com/macklpgr/measured-heat/issues).

## Research and review

OpenAI Codex developed the mathematics and wrote the preprint under Mack Grenfell’s direction. The work has had AI checks. No human verification or peer review is claimed. The paper is licensed under [CC BY 4.0](paper/LICENSE) and the code under [MIT](LICENSE).
