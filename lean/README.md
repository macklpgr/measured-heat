# Measured heat in Lean 4

Let $u(t)=\langle f,\exp(tA)g\rangle$ for a finite real symmetric matrix $A$ with nonnegative off-diagonal entries, and nonnegative Euclidean unit vectors $f,g$. When $u$ is positive at some positive time, it is positive at every positive time. In that case the function

$$
x\longmapsto -\sqrt x\,\log u(\sqrt x)
$$

is concave on $(0,\infty)$. The Lean proof of this statement does not require a spectral bound. If $\langle v,Av\rangle\le0$ for every real $v$, it also proves, for $s=-\log u$,

$$
|t s'(t)|\le s(t),\qquad
t^2 s''(t)\le s(t)-t s'(t)\le 2s(t).
$$

For $A=S-I$ with $S$ symmetric substochastic, [Boundary.lean](Boundary.lean) proves a dichotomy. Either $u$ vanishes identically at positive times or $0<u\le1$ there, $\log u$ is twice continuously differentiable and $t^2(\log u)''\ge2\log u$. The latter is the positive-measurement case of [Sağlam, FOCS 2018, Conjecture VI.1, p. 977](https://ieee-focs.org/FOCS-2018-Papers/pdfs/59f967.pdf#page=11). The logarithm in the question is undefined when the two inputs lie in different components. The inequality after multiplying through by $u^2$ extends to all nonnegative times, including zero measurements, using the convention $0^2\log 0=0$.

[Read the short mathematical proof](Proof.md) · [Inspect the declarations and audit](audit-output.txt)

## What Lean checks

| Declaration in MeasuredHeat | Content |
| --- | --- |
| [measure_support](Kernel.lean) | Positivity propagates to every positive time. The proof uses the power series of a shifted matrix. |
| [finite_concave](Concavity.lean) | The full finite matrix exponential statement, including vectors with zero entries. |
| [finite_differential](Finite.lean) | Both derivative bounds under the nonpositive quadratic form condition. |
| [saglam](Saglam.lean) | The log inequality for the specific matrix $S-I$, with the quadratic form condition proved from the row sums. |
| [saglam_dichotomy](Boundary.lean) | The zero case, the range, the regularity and the log inequality in a single statement. |
| [boundary_inequality](Boundary.lean) | $2u^2\log u\le t^2(uu''-(u')^2)$ for $t\ge0$. |

The Lean proof compares the heat equations at three durations. It gives a second proof of the finite result. The variational identity used in the manuscript, optimality of the constant two on cycles, the general semigroup extension, the norm extension and the communication result are outside this formalization.

All 15 declarations in [Audit.lean](Audit.lean) use only `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](audit-output.txt) includes compilation and a separate kernel replay of the exported declarations and their transitive dependencies. These checks establish the formal statements. They do not establish historical priority or constitute human peer review.

## Reproduce

Use Lean 4.37.1 with the included [toolchain](lean-toolchain) and [pinned Mathlib manifest](lake-manifest.json). From this directory run

```sh
export LEAN_NUM_THREADS=2
lake exe cache get $(awk '/^import Mathlib/ {print $2}' *.lean | sort -u)
lake env ./verify.sh
```

[verify.sh](verify.sh) compiles each module into a fresh directory with warnings treated as errors. It prints the statements and axiom reports, then runs [replay.sh](replay.sh) to export the proofs using `leanexport` and check the export with `leanchecker --from-export`. The temporary build and export are removed on exit. An ordinary `lake build` also builds the proof modules.

OpenAI Codex, directed by Mack Grenfell, developed this alternative proof and the Lean files. No human verification is claimed.
